"""Independent integer certificate for (8)–(9) and rational checks for Theorem 1.

Run with Python 3.10+ and NumPy. All inputs are the constants in NOTES.md.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

import numpy as np


MESH, WIDTH, EDGE, FLAT = 320, 186, 82, 79
CAP = 10 * WIDTH
BETA = Fraction(243, 1000)
DEN = 16 * WIDTH**2
PEN_DEN = DEN * EDGE**2
# With this lattice, the two terms of the shift price have a common
# denominator PEN_DEN**2 / 256 and small integer multipliers 123 and 1.
SCALE = PEN_DEN // (256 * 123)
assert SCALE == 118203 and PEN_DEN == 256 * 123 * SCALE


def kernel(r):
    return 5 * WIDTH**2 * (r == 0) + 11 * np.maximum(WIDTH - r, 0)


def transfer(r):
    return 11 * np.clip(WIDTH - r, 0, FLAT)


def trial_potential(c):
    """Apply DEN*K by second differences of a twice-integrated array."""
    padded = np.pad(c, ((0, 0), (WIDTH + 1, WIDTH - 1)))
    primitive = padded.cumsum(axis=1).cumsum(axis=1)
    tent = (primitive[:, 2*WIDTH:] + primitive[:, :-2*WIDTH]
            - 2 * primitive[:, WIDTH:-WIDTH])
    return 5 * WIDTH**2 * c + 11 * tent


def box_sums(c):
    prefix = np.pad(c.cumsum(axis=1), ((0, 0), (1, 0)))
    return prefix[:, WIDTH:] - prefix[:, :-WIDTH]


def sum_squares(values):
    # Each subtotal fits in int64, including for the length-WIDTH window sums.
    total = 0
    for start in range(0, len(values), 256):
        part = values[start:start+256]
        total += int(part @ part)
    return total


def pulse_envelope(n):
    u = np.arange(-2, n + 1, dtype=np.int64)
    distance = np.maximum(0, np.minimum(u, n - u - 2))
    return np.maximum(EDGE - distance, 0)**2


def maximum_price(n, b, c):
    """Exact maximum over shifts of both price terms, in units 256/PEN_DEN**2."""
    envelope = pulse_envelope(n)
    if n - 2*EDGE >= len(b):
        # The nearest nodes of the two supports are n-2*EDGE nodes apart.
        # A shift sees at most one pulse on these len(b) consecutive sites.
        pulses = (envelope[:EDGE+2], envelope[-(EDGE+2):])
    else:
        pulses = (envelope,)
    linear, square = b * c, b**2
    best = 0
    for h in pulses:
        # Full correlation enumerates every relative placement with nonempty
        # overlap. Both summands use the same placement.
        scores = (123 * np.correlate(h, linear, "full")
                  + np.correlate(h**2, square, "full"))
        best = max(best, int(scores.max()))
    return best


def verify_blocks(n, blocks, cuts=()):
    """Construct fresh charges, then verify both inequalities on each block."""
    nodes = np.arange(n + 1, dtype=np.int64)
    left, right = np.asarray(blocks, dtype=np.int64).T
    far = np.maximum(abs(nodes - left[:, None]), abs(nodes - right[:, None]))
    h = np.maximum(EDGE - right - 1, 0)**2
    local = (MESH//2 * SCALE * (EDGE**2 * kernel(far) + h[:, None] * transfer(far))
             // EDGE**2)
    target = DEN * SCALE

    # Projected residual steps only propose a witness. A diagonal correction
    # raises every deficient coordinate, and all entries of K are nonnegative.
    c = np.full(far.shape, SCALE, dtype=np.int64)
    for _ in range(25):
        residual = target - trial_potential(c) - local
        c = np.clip(c + (3*residual + DEN) // (2*DEN), 0, 3*SCALE)
    for cut in cuts:
        c[:, cut-2*WIDTH:cut+2*WIDTH+1] = SCALE
    deficit = np.maximum(0, target - trial_potential(c) - local)
    diagonal = int(kernel(np.int64(0)))
    c += (deficit + diagonal - 1) // diagonal
    assert (0 <= c).all() and (c <= 4*SCALE).all()

    # An independent evaluation uses the Gram representation of the wide tent.
    windows = box_sums(np.pad(c, ((0, 0), (WIDTH-1, WIDTH-1))))
    actual = 5 * WIDTH**2 * c + 11 * box_sums(windows)
    assert (actual + local >= target).all(), (n, blocks, "potential (8)")
    for cut in cuts:
        assert len(blocks) == 1 and left[0] == right[0]
        shoulder = slice(cut-WIDTH, cut+WIDTH+1)
        assert (c[:, shoulder] == SCALE).all() and (far[:, shoulder] >= WIDTH).all()

    gaps = []
    for row, (lo, hi) in enumerate(blocks):
        energy = 5*WIDTH**2 * sum_squares(c[row]) + 11 * sum_squares(windows[row])
        active = slice(max(0, lo-WIDTH+1), min(n, hi+WIDTH-1)+1)
        near = np.maximum(0, np.maximum(lo - nodes[active], nodes[active] - hi))
        price = maximum_price(n, transfer(near), c[row, active])
        gap = (Fraction(n, MESH) - Fraction(energy, DEN*SCALE**2*MESH)
               - Fraction(256 * price, PEN_DEN**2))
        gaps.append(gap)
    return gaps


def check_integer_bounds():
    # Bounds for every signed-int64 operation in the checking path and proposer.
    sites = 2*CAP + 1
    mass = 4*SCALE
    limit = 2**63
    assert 4 * (sites+2*WIDTH)**2 * mass < limit
    assert 256 * (WIDTH*mass)**2 < limit
    assert DEN * mass < limit
    local_product = MESH//2 * SCALE * EDGE**2 * (int(kernel(np.int64(0))) + 11*FLAT)
    assert local_product < limit
    assert 3 * (DEN * mass + local_product//EDGE**2) + DEN < limit
    # At most two pulses of EDGE+2 nonnegative terms each.
    incidence = EDGE**2 * 11*FLAT
    assert 2 * (EDGE+2) * (123 * incidence * mass + incidence**2) < limit
    assert sum(int(kernel(np.int64(abs(j)))) for j in range(-WIDTH, WIDTH+1)) == DEN
    assert CAP > 2*WIDTH+2*EDGE+3


def check_formulas():
    """Compare optimized operations with their defining sums at sample positions."""
    def p(u):
        return min(EDGE, EDGE-u)**2 if -2 <= u < EDGE else 0

    js = np.arange(2*WIDTH + 17, dtype=np.int64)
    c = (js**2 % 47)[None, :]
    direct = c @ kernel(abs(js[:, None] - js))
    assert np.array_equal(direct, trial_potential(c))
    for n, size in ((320, 301), (532, 370), (536, 372), (800, 211)):
        r = np.arange(size, dtype=np.int64)
        charges = SCALE + r % 23
        b = transfer(abs(r - size//2))
        literal = 0
        # H_(j+l) from (7), including its closed endpoint cells.
        for shift in range(-size-1, n+1):
            heights = np.fromiter((p(j+shift) + p(n-j-shift-2) for j in range(size)),
                                  dtype=np.int64, count=size)
            v = heights*b
            literal = max(literal, 123*int(v @ charges) + int(v @ v))
        assert maximum_price(n, b, charges) == literal


def check_grid():
    check_integer_bounds()
    check_formulas()
    seen = np.zeros((CAP+1, CAP+1), dtype=bool)
    smallest = None
    witness_count = 0
    for n in range(MESH, 2*CAP+1):
        first, last = max(0, n-CAP), n//2
        if n >= CAP:
            # Clipping a long arm can change n mod 4. Verify every boundary
            # singleton, with a shoulder in each arm of length CAP.
            cuts = [first + CAP//2]
            if first == CAP:
                cuts.append(CAP//2)
            gap, = verify_blocks(n, [(first, first)], cuts)
            assert gap >= BETA, (n, first, "stretch", gap)
            seen[first, CAP] = True
            if smallest is None or gap < smallest[0]:
                smallest = (gap, n, first, first)
            witness_count += 1
            first += 1
        if n % 4:
            continue
        blocks = [(lo, min(lo+23, last)) for lo in range(first, last+1, 24)]
        while blocks:
            retry = []
            for (lo, hi), gap in zip(blocks, verify_blocks(n, blocks), strict=True):
                if gap < BETA:
                    assert lo < hi, (n, lo, gap)
                    middle = (lo+hi)//2
                    retry.extend(((lo, middle), (middle+1, hi)))
                    continue
                centers = np.arange(lo, hi+1)
                seen[centers, n-centers] = True
                if smallest is None or gap < smallest[0]:
                    smallest = (gap, n, lo, hi)
                witness_count += 1
            blocks = retry
    # Count and check the requested pairs in arm coordinates, independently
    # of the length/block traversal above.
    checked = 0
    for short in range(CAP+1):
        for long in range(max(short, MESH-short), CAP+1):
            if (short + long) % 4 == 0:
                assert seen[short, long]
                checked += 1
    assert checked == 426981 and seen[:, CAP].all()
    gain, n, lo, hi = smallest
    print(f"Verified {checked:,} reflected pairs and {CAP+1:,} extensible singletons "
          f"using {witness_count:,} witnesses")
    print(f"Smallest certified gain is {gain} (>= {gain*10**9//1}/10^9) "
          f"at n={n}, i={lo}..{hi}")


def packing_loss(outsiders, seed, j, h, level, progressions, quads):
    """Count discarded incidences from (1), before applying any kernel weights."""
    return (8 * outsiders**2 * j * seed / h**2
            + outsiders * level * (1 + 300*j + 8*h) + 48*progressions + 100*quads)


def outward(x, digits=6):
    """A strict upward decimal bound from an exact nonnegative fraction."""
    den = 10**digits
    k = x*den//1 + 1
    return f"{k//den}.{k%den:0{digits}d}"


def finite_row(exponent, gamma, coefficient, error_bound, count_bound, q, delta, rho):
    assert exponent % 32 == 0
    w = Fraction(2**(exponent//32))
    m = w**16
    eta, kappa = gamma/4, q+gamma
    ln2_upper = Fraction(7, 10)
    assert sum((1, ln2_upper, ln2_upper**2/2, ln2_upper**3/6)) > 2
    logm = (exponent//2) * ln2_upper
    logM = 2*logm

    # First difference graph and first terminal graph. Use uniform ceiling
    # bounds, including at the endpoint where the powers happen to be integers.
    h_upper, y_upper = 2*w**14, 1 + 4*w**4*logM
    outer_n, outer_L = 6*w**18, 2*w**4
    outer_f = 12*outer_n/(w**4*m)
    assert h_upper <= Fraction(4, 5)*m and h_upper + y_upper + 4*w**18 <= outer_n
    assert outer_f == 72/w**2 and outer_f <= Fraction(1, 20)
    assert m >= 5 and 12 <= w**4 and outer_L**2 <= outer_n
    outer_q4, outer_p = outer_n * outer_L**3, 160*w**29
    assert outer_p**2 >= 39 * outer_n**3 * outer_L
    assert 2*(4*m)*2 <= (w**10)**2
    discard = packing_loss(4*m, m, 2, w**10, outer_L, outer_p, outer_q4) / m**2
    assert discard == 256/w**4 + 8*(601/w**12 + 8/w**2) + 7680/w**3 + 4800/w**2
    assert 2 + discard < 3 * Fraction(3, 4)

    # Recalculate (11) from the unweighted packing loss, the restored
    # diagonal and excess, and |B'| <= 2m/R. Track both endpoints separately.
    n, level, heavy = 4*m, 2*w**2, w**12
    f = 12*n/(w**2*m)
    j, q4, progs = 3*level**2, n*level**3, 80*w**25
    assert 12 <= w**2 and level**2 <= n and progs**2 >= 39*n**3*level
    assert Fraction(4, 5) < q < kappa <= 1-1/m and 0 < eta < Fraction(1, 4)
    assert f <= gamma/4 and q+eta <= kappa-f and kappa**2 <= coefficient**2*q
    assert (n + 8*q4)/m**2 == 4/m + 256/w**10 <= eta**2/4
    radius_max = 2*delta/eta + rho
    assert 1 <= radius_max <= m/2 and 1+rho+radius_max/m <= 2
    assert 2*(2*m)*j <= heavy**2
    peak = Fraction(MESH * int(kernel(np.int64(0))), DEN)
    assert peak == Fraction(9410, 93)
    ratios = []
    for radius in (Fraction(1), radius_max):
        loss = packing_loss(2*m/radius, 2*m, j, heavy, level, progs, q4)
        error = peak * (radius/m)**2 * (2*loss + 8*q4 + 2*m)
        polynomial = (1536/w**4 + 8*radius*(1/w**14 + 3600/w**10 + 8/w**2)
                      + radius**2*(7680/w**7 + 6656/w**10 + 2/m))
        assert error == peak*polynomial
        ratios.append(error / (2*eta*(1-rho)*radius))
    assert max(ratios) < error_bound < 1

    # Count the seed T, first graph answers, both refinement records, and
    # the binomial mode separately. The exponent in the tail is per m.
    seed_cost = h_upper/m * (1 + Fraction(9, 8)*logm)
    first_answers = (1+y_upper)*logM/m
    refinements = outer_f*(1+logm/4) + f*(1+logm/8)
    mode_cost = 2*logM/m
    entropy = seed_cost + first_answers + refinements + mode_cost
    assert entropy == (122 + Fraction(105, 4)*logm)/w**2 + (4/m + 4*logM/w**12)*logM
    z = kappa - f - q*(1+eta)
    assert z >= gamma/2
    rate = z**2 / (2*(1+eta)*q*delta)
    assert entropy/rate < count_bound < 1

    # Check both adjacent binomial masses at the claimed first integer N.
    size = 2**exponent
    interval = size // q
    assert size <= interval <= 2*size and interval >= m**2
    assert size < (interval+1)*q < size+1
    assert (interval-size+1)*q > size*delta and (interval-size)*q < (size+1)*delta
    print(f"N >= 2^{exponent}, c={coefficient}, discard < {outward(discard, 9)}, "
          f"E(1)/allowance < {outward(ratios[0])}, "
          f"E(R*)/allowance < {outward(ratios[1])}, K/D* < {outward(entropy/rate)}")


def check_constants():
    rho = Fraction(4, 2*MESH)
    delta = (BETA - rho**2) / 2
    q = 1 - delta
    assert rho == Fraction(1, 160) and 2*delta == Fraction(31099, 128000)
    assert 1/delta == Fraction(256000, 31099) < Fraction(33, 4)
    assert q == Fraction(224901, 256000) and Fraction(1, 2) < q < 1
    den = 10**14
    root = isqrt(q.numerator*den**2 // q.denominator)
    assert Fraction(root, den)**2 < q < Fraction(root+1, den)**2
    assert Fraction("0.93729372")**2 < q < Fraction("0.93729373")**2
    print(f"s={1/delta}, q={q}, sqrt(q) in ({root}/{den}, {root+1}/{den})")
    for exponent, gamma, c, inc, cost in (
        (384, "0.011", "0.95", "0.071", "0.633"),
        (448, "0.0025", "0.94", "0.020", "0.887"),
        (512, "0.00065", "0.938", "0.005", "0.933"),
        (768, "0.0000058", "0.9373", "0.001", "0.266"),
    ):
        finite_row(exponent, Fraction(gamma), Fraction(c), Fraction(inc), Fraction(cost),
                   q, delta, rho)


def check_fibres():
    # With x^3 = -x-4 over F_11, these are the exponents j for which x^j
    # has zero x^2 coefficient. Verify the difference-set property directly.
    modulus = 133
    residues = (0, 1, 3, 15, 46, 71, 75, 84, 94, 101, 112, 128)
    differences = [(a-b) % modulus for a in residues for b in residues if a != b]
    assert sorted(differences) == list(range(1, modulus))
    for length in (332, 399):
        mean = Fraction(len(residues)*length, modulus)
        lifts = [[x for x in range(1, length+1) if (x-shift) % modulus in residues]
                 for shift in range(modulus)]
        vertices = min(lifts, key=lambda v: abs(len(v)-mean))
        assert abs(len(vertices)-mean) <= 1
        fibres = [[x for x in vertices if x % modulus == r] for r in range(modulus)]
        fibres = [group for group in fibres if group]
        target = {group[0] for group in fibres}
        assert len(target) == len(residues)
        assert len({x+y for x in target for y in target if x <= y}) == 12*13//2
        active = [t for t in combinations(vertices, 4) if t[0]+t[3] == t[1]+t[2]]
        edges = set()
        level = 4
        while True:
            assert all(sum(v in edge for edge in edges) < level for v in vertices)
            counts = Counter(pair for t in active for pair in combinations(t, 2))
            assert all(k <= 9 for (a, b), k in counts.items() if (a-b) % modulus)
            eligible = [pair for pair, k in counts.items() if k >= level**2]
            if not eligible:
                break
            edge = min(eligible)
            assert edge[0] % modulus == edge[1] % modulus and not target.issuperset(edge)
            edges.add(edge)
            active = [t for t in active if not (edge[0] in t and edge[1] in t)]
        assert edges and all(sum(v in t for t in active) < level**3 for v in vertices)
        alpha = sum(max(k for k in range(len(group)+1) for subset in combinations(group, k)
                        if all(pair not in edges for pair in combinations(subset, 2)))
                    for group in fibres)
        print(f"Singer lift at M={length} has |C|={len(vertices)}, "
              f"{len(edges)} edges and alpha={alpha}")
    lo, hi = Fraction("2.61803398"), Fraction("2.61803400")
    assert lo > 2 and lo**2-3*lo+1 < 0 < hi**2-3*hi+1
    lo, hi = Fraction("0.7861513"), Fraction("0.7861514")
    assert lo**4 + lo**2 < 1 < hi**4 + hi**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification needs assertions enabled")
    check_constants()
    check_fibres()
    check_grid()
