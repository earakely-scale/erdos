"""Check every clipped pair against IntegerRow and its specified shoulders."""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import numpy as np

from rows import BOTH, HERE, ITERATIONS, MERGE, RADIUS, STEP, decode

D = 65536
K = 16 * 186**2
P = K * 82**2
BETA = Fraction(243, 1000)
KERNEL = np.array([5*186**2*(r == 0) + 11*(186-abs(r)) for r in range(-185, 186)],
                  dtype=np.int64)
PULSE = np.array([min(82, 84-t)**2 for t in range(84)], dtype=np.int64)


def require(test, message):
    if not test:
        raise ValueError(message)


def check_shapes(data):
    p = data["profiles"]
    arrays = [p["end"], p["center"], *p["merged"]]
    sizes = [RADIUS+1, 2*RADIUS+1, *(a+RADIUS+1 for a in range(0, MERGE, STEP))]
    require(len(arrays) == len(sizes), "missing merged profiles")
    for array, size in zip(arrays, sizes, strict=True):
        require(len(array) == size and all(type(x) is int and 0 <= x <= 4*D for x in array),
                f"invalid profile of expected size {size}")
    require(len(data["boundary"]) == 1861 and len(data["rays"]) == BOTH, "missing cut recipes")
    require(sum(map(int, KERNEL)) == K and int(KERNEL[185]) == 175026, "wrong kernel sum or diagonal")
    # Per-stage int64 bounds. Energy totals and weighted price numerators use Python integers.
    require(32*K*(4*D)**2 < 2**63, "energy subtotal overflow")
    require(320*D*(82**2*max(map(int, KERNEL))+81**2*869) + 2*82**2*K*4*D < 2**63,
            "potential comparison overflow")
    require(2*84*869*4*D*82**2 < 2**63 and 2*84*869**2*82**4 < 2**63,
            "pulse convolution overflow")


def coverage(data):
    lengths = defaultdict(list)
    for n, lo, hi, steps in data["blocks"]:
        require(all(type(x) is int for x in (n, lo, hi, steps)), "noninteger block")
        require(320 <= n <= 3720 and n % 4 == 0 and steps in ITERATIONS, f"invalid block at {n}")
        lengths[n].append((lo, hi))
    count = 0
    for n in range(320, 3721, 4):
        first = max(0, n-1859)
        for lo, hi in sorted(lengths[n]):
            require(first == lo <= hi <= n//2, f"gap or overlap at length {n}, center {first}")
            count += hi-lo+1
            first = hi+1
        require(first > n//2, f"uncovered center {first} at length {n}")
    on_boundary = sum((a+1860) % 4 == 0 for a in range(1861))
    require(count+on_boundary == 426981, "incorrect stride total")
    return count, on_boundary


def pulse_scores(weights, charges, pulse):
    linear = np.convolve(weights*charges, pulse)
    square = np.convolve(weights**2, pulse**2)
    return P*linear.astype(object) + (256*D)*square.astype(object)


def shift_numerator(weights, charges, n):
    """Place both short pulse correlations on one coefficient axis, then maximize."""
    left = pulse_scores(weights, charges, PULSE)
    right = pulse_scores(weights, charges, PULSE[::-1])
    separation = n - 81
    peak = max(left.max(), right.max())
    overlap = len(left) - separation
    if overlap > 0:
        peak = max(peak, (left[separation:] + right[:overlap]).max())
    return int(peak), overlap > 0


def check_row(n, lo, hi, c, cuts):
    require(320 <= n <= 3720 and 0 <= lo <= hi <= n//2 and n-lo <= 1860, "row outside domain")
    require(c.shape == (n+1,) and c.dtype == np.int64 and np.all((0 <= c) & (c <= 4*D)),
            "charge outside [0,4D]")
    j = np.arange(n+1, dtype=np.int64)
    for cut in cuts:
        require(lo == hi and 186 <= cut <= n-186, "invalid cut")
        shoulder = abs(j-cut) <= 186
        require(np.all(c[shoulder] == D) and np.all(abs(j[shoulder]-lo) >= 186), "failed shoulder")

    # This direct kernel convolution is independent of the decoder's double box sum.
    potential = np.convolve(c, KERNEL)[185:185+n+1]
    far = np.maximum(abs(j-lo), abs(j-hi))
    residual = np.maximum(0, 186-far)
    local = 82**2*(5*186**2*(far == 0)+11*residual) + max(0, 81-hi)**2*11*np.minimum(79, residual)
    require(np.all(2*82**2*potential + 320*D*local >= 2*82**2*K*D), "deficient node potential")

    energy = sum(map(int, np.add.reduceat(c*potential, np.arange(0, n+1, 32))))
    near = np.maximum(0, np.maximum(lo-j, j-hi))
    active = near < 186
    weights = 11*np.minimum(79, 186-near[active])
    price, coupled = shift_numerator(weights, c[active], n)
    surplus = Fraction(n, 320) - Fraction(energy, 320*K*D**2) - Fraction(price, D*P**2) - BETA
    require(surplus > 0, f"nonpositive surplus {surplus}")
    return surplus, coupled


def literal_coefficients(n, lo, hi, c):
    """Evaluate the numerator in the written sum for every integer shift."""
    first, last = max(0, lo-185), min(n, hi+185)
    weights = [11*min(79, 186-max(0, lo-j, j-hi)) for j in range(first, last+1)]
    charges = [int(c[j]) for j in range(first, last+1)]

    def pulse(u):
        return min(82, 82-u)**2 if -2 <= u < 82 else 0

    env = [(u, v) for u in range(-2, n+1) if (v := pulse(u)+pulse(n-u-2))]
    scores = [0]*(2*n+3)
    for j, (weight, charge) in enumerate(zip(weights, charges, strict=True), first):
        for u, h in env:
            v = weight*h
            scores[n+2+u-j] += P*v*charge + 256*D*v*v
    return scores


def literal_shift(n, i, c):
    """Compare every coefficient of the direct sum with the two short convolutions."""
    scores = literal_coefficients(n, i, i, c)
    first, last = max(0, i-185), min(n, i+185)
    j = np.arange(first, last+1, dtype=np.int64)
    weights = 11*np.minimum(79, 186-abs(i-j))
    charges = c[first:last+1]
    left = pulse_scores(weights, charges, PULSE)
    right = pulse_scores(weights, charges, PULSE[::-1])
    for s in range(2*n+3):
        t = 2*n+2-s-first
        u = t-(n-81)
        coefficient = (left[t] if 0 <= t < len(left) else 0) + (right[u] if 0 <= u < len(right) else 0)
        require(scores[s] == coefficient, f"literal shift mismatch at {(n, i, s)}")


def run(data):
    check_shapes(data)
    interior, on_boundary = coverage(data)
    p = data["profiles"]
    least = {}
    counts = Counter()
    steps_used = Counter()

    def check(kind, n, lo, hi, steps, cuts=()):
        require(type(steps) is int and steps in ITERATIONS, "invalid iteration count")
        c = decode(p, n, lo, hi, steps, cuts)
        result, coupled = check_row(n, lo, hi, c, cuts)
        record = (result, n, lo, hi)
        least[kind] = min(least.get(kind, record), record)
        counts[kind] += 1
        counts["coupled"] += int(coupled)
        steps_used[steps] += 1
        if n == 356 and lo <= 40 and 43 <= hi:
            print(f"Tight block n={n}, centers {lo}..{hi}, surplus {result}")
            for i in range(40, 44):
                check_row(n, i, i, c, ())
                literal_shift(n, i, c)
            counts["tight"] += 1

    check("short double cut", 2*BOTH, BOTH, BOTH, data["both"], (BOTH+BOTH//2, BOTH//2))
    caps = Counter()
    short_interior = 0
    for a, (b, steps) in enumerate(data["rays"]):
        require(type(b) is int and max(320-a, a) <= b <= 1860, "invalid cap")
        check("short right cut", a+b, a, a, steps, (a+b//2,))
        caps[b] += 1
        first = max(a, 320-a)
        short_interior += len(range(first + (-(a+first)) % 4, b, 4))
    for a, steps in enumerate(data["boundary"]):
        cuts = (a+930, a-930) if a == 1860 else (a+930,)
        check("clipped boundary", a+1860, a, a, steps, cuts)
    for n, lo, hi, steps in data["blocks"]:
        check("direct", n, lo, hi, steps)
    require(counts["tight"] == 1, "tight reference block missing")
    print(f"{interior:,} directly covered centers with b < 1860, {on_boundary:,} on-stride boundaries")
    print(f"{interior+on_boundary:,} stride pairs + {1861-on_boundary:,} off-stride boundaries "
          f"= {interior+1861:,} BaseRows cases")
    print(f"{short_interior:,} interior stride pairs below the shorter cuts. Right caps {sorted(caps.items())}")
    print(f"{counts['direct']:,} direct blocks, 1,861 clipped boundary vectors, 1,161 shorter cut vectors")
    print(f"{counts['coupled']:,} records have overlapping pulse supports. Steps {sorted(steps_used.items())}")
    for kind, (value, n, lo, hi) in least.items():
        print(f"Least exact surplus for {kind} is {value} at n={n}, centers {lo}..{hi}")


def case_recipe(data, n, i):
    require(0 <= i <= n//2 and 320 <= n and n-i <= 1860, "outside the reflected clipped domain")
    if n-i == 1860:
        lo = hi = i
        steps = data["boundary"][i]
        cuts = (i+930, i-930) if i == 1860 else (i+930,)
    else:
        require(n % 4 == 0, "outside the stride and clipped boundary")
        (lo, hi, steps), = [(lo, hi, steps) for length, lo, hi, steps in data["blocks"]
                            if n == length and lo <= i <= hi]
        cuts = ()
    return lo, hi, steps, cuts


def inspect_case(data, n, i, output):
    lo, hi, steps, cuts = case_recipe(data, n, i)
    c = decode(data["profiles"], n, lo, hi, steps, cuts)
    block, _ = check_row(n, lo, hi, c, cuts)
    center, _ = check_row(n, i, i, c, cuts)
    literal_shift(n, i, c)
    print(f"n={n}, i={i}, witness block {lo}..{hi}, {steps} steps, cuts {list(cuts)}, D={D}")
    print(f"Block surplus {block}. Individual surplus {center}. All {2*n+3} literal shifts agree.")
    if output is not None:
        output.write_text(json.dumps({"n": n, "i": i, "block": [lo, hi], "cuts": cuts,
                                      "D": D, "charges": c.tolist()}) + "\n")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=HERE/"rows.json")
    cli.add_argument("--case", nargs=2, type=int, metavar=("N", "I"),
                     help="inspect one reflected center, including every literal shift")
    cli.add_argument("--output", type=Path, help="write the chosen case's decoded charge vector")
    args = cli.parse_args()
    data = json.loads(args.data.read_text())
    if args.case:
        check_shapes(data)
        coverage(data)
        inspect_case(data, *args.case, args.output)
    else:
        if args.output:
            cli.error("--output requires --case")
        run(data)


if __name__ == "__main__":
    main()
