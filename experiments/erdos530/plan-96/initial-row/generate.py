"""Generate the packed charge witnesses for the R = 25/2 outer cover."""

import argparse
import json
from itertools import accumulate
from math import isqrt
from pathlib import Path


WIDTH = 128
NODES = WIDTH + 2
UNIT = 2**20
HALF_SIZE = 192  # s/R
# (half-width in grid steps, forward slope, backward slope)
TENTS = ((128, 1024, 0), (72, 0, 832), (16, 4096, 0), (1, 4194304, 4194304))
KERNEL = [(h, f + b) for h, f, b in TENTS]


def scores(forward):
    tents = [(h, f if forward else b) for h, f, b in TENTS]

    def score(d):
        weight = sum(c * max(h - d, 0) for h, c in tents)
        return max(0, isqrt(4 * weight) - 1)

    return [score(d) for d in range(NODES)]


def potentials(a):
    """Multiply by the tent kernel using prefix sums of charge and first moment."""
    mass = list(accumulate(a, initial=0))
    moment = list(accumulate((k * x for k, x in enumerate(a)), initial=0))
    result = [0] * NODES
    for h, c in KERNEL:
        for j in range(NODES):
            lo, hi = max(0, j - h), min(NODES, j + h + 1)
            # Split the sum at j; the tent is affine on each half.
            left = (h - j) * (mass[j] - mass[lo]) + moment[j] - moment[lo]
            right = (h + j) * (mass[hi] - mass[j]) - (moment[hi] - moment[j])
            result[j] += c * (left + right)
    return result


def project(y, scale, mass):
    """Floor the Euclidean projection of y/scale onto the simplex of given mass."""
    ordered = sorted(y, reverse=True)
    total = 0
    for count, value in enumerate(ordered, 1):
        total += value
        offset = total - mass * scale
        if count == len(y) or count * ordered[count] <= offset:
            return [max(0, (count * z - offset) // (count * scale)) for z in y]
    raise ValueError("empty charge vector")


def witness(z):
    # The two-sided sum of (h - |d|)_+ over integer d is h². Its weighted sum
    # bounds the spectral norm, and gives a fixed step for projected descent.
    step_den = sum(c * h**2 for h, c in KERNEL)
    mass = 23 * UNIT // 25
    a = [mass // NODES] * NODES
    for _ in range(64):
        p = potentials(a)
        y = [step_den * x - v - UNIT * HALF_SIZE * s for x, v, s in zip(a, p, z)]
        updated = project(y, step_den, mass)
        if a == updated:
            break
        a = updated
    level = min(v + UNIT * HALF_SIZE * s for v, s in zip(potentials(a), z)) // UNIT
    return level, a


def pack(values, bits):
    if any(not 0 <= x < 2**bits for x in values):
        raise ValueError(f"value exceeds {bits}-bit slot")
    return hex(sum(x << (bits * i) for i, x in enumerate(values)))


def generate():
    forward, backward = scores(True), scores(False)
    forward[0] = backward[0] = min(forward[0], backward[0])
    rows = []
    for i in range(WIDTH // 2 + 1):
        z = [(forward if j > i else backward)[abs(j - i)] for j in range(NODES)]
        level, a = witness(z)
        rows.append([level, pack(a, 16)])
    return {"forward": pack(forward, 13), "backward": pack(backward, 13), "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(json.dumps(generate(), indent=2) + "\n", encoding="ascii")
