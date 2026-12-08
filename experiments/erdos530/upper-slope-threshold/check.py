"""Exact finite thresholds for the endpoint-weighted Sidon bound. Python 3.10+."""

import argparse
from collections import Counter
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import ceil, isqrt


BETA = F(243, 1000)
RHO = F(1, 160)
DELTA = (BETA - RHO**2) / 2
Q = 1 - DELTA
PEAK = F(9410, 93)
C = F(33, 32)
A = F(19, 10)
LOG2_HI = F(693147181, 10**9)
ENDS = [F(7, 8)] + [1 + F(i, 64) for i in range(58)] + [A]
BANDS = list(zip(ENDS, ENDS[1:]))

# Exponent of m0, first level, final level, published coefficient.
ROWS = (
    (121, 25 << 28, 33 << 15, '0.94'),
    (158, 7 << 41, 3 << 26, '0.9375'),
    (171, 55 << 42, 37 << 25, '0.937378481'),
    (210, 35 << 55, 17 << 34, '0.9373'),
    (325, 25 << 92, 19 << 57, '0.93729373'),
    (512, 25 << 153, 13 << 95, '0.937293727307516'),
    (768, 1 << 245, 1 << 150, '0.937293727307507377'),
)


def root_floor(n, degree):
    if degree == 2:
        return isqrt(n)
    assert degree == 3
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**3 == n else lo


def root_hi(x, degree, bits):
    """Outward fixed-point bound on a nonnegative root, with an exact postcheck."""
    x = F(x)
    assert x >= 0
    unit = 1 << bits
    r = root_floor((x.numerator << (bits * degree)) // x.denominator, degree)
    low, high = F(r, unit), F(r + 1, unit)
    assert low**degree <= x < high**degree
    return high


def small_log_bounds(y):
    """atanh series for log(y), 1 <= y <= 2."""
    assert 1 <= y <= 2
    v = (y - 1) / (y + 1)
    lower = 2 * sum(v**(2*j + 1) / (2*j + 1) for j in range(10))
    return lower, lower + 2*v**21 / (21*(1-v*v))


def log_hi(x):
    x = F(x)
    assert x >= 1
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 1 << exponent:
        exponent -= 1
    _, upper = small_log_bounds(x / (1 << exponent))
    scale = 1 << 48
    return exponent * LOG2_HI + F(ceil(upper * scale), scale)


def record(level, lower_size):
    """Upper fraction for final records when |U|/m >= lower_size."""
    removed = A - lower_size
    edges = 3 * removed + lower_size / 2
    triples = 24*removed + 8*lower_size/3 + (2 + F(2, level))*edges
    return (removed + edges/8 + triples/1024) / level


@dataclass
class Band:
    lower: F
    upper: F
    fingerprint: F
    eta: F
    cost: F
    target: F


@dataclass
class Certificate:
    target: F
    first_error: F
    first_record: F
    outer_cost: F
    first_cost: F
    bands: list[Band]


def certificate(m, first, level) -> Certificate | None:
    """Certify a row, or skip parameters outside the sufficient range in the proof."""
    if m < 4096 or first < 12 or level < 1024 or first**2 > 2*m or 1024*level**2 > A*m:
        return None
    bits = m.bit_length() + 47
    inv_m = F(1, m)
    inv_sqrt = root_hi(inv_m, 2, bits)
    log_m = log_hi(m)
    assert Q - F(3, level) >= F(7, 8)
    assert record(level, F(0)) < F(3, level)
    assert F(1) + RHO + F(1, 64) <= C
    assert 39*2**3 < 18**2 and 39*A**3 < 17**2

    # Sampling, refinement on 105m points, and the mode and band-count factors.
    p = root_hi(24576 * 2*log_m*inv_m, 3, bits)
    if p >= 1:
        return None
    outer_cost = (2*p + inv_m) * 2*log_m
    f1 = F(12*105, first)
    first_cost = f1 * (1 + log_hi(F(first, 12)))
    mode_and_bands = (2*log_m + LOG2_HI + log_hi(len(BANDS))) * inv_m
    common = outer_cost + first_cost + mode_and_bands
    assert 2*C*2 <= 3**2
    first_error = PEAK * (
        32*C**2 * inv_sqrt/3 + 2*C*first*(601*inv_m + 6*inv_sqrt)
        + 96*18*root_hi(first*inv_m, 2, bits) + (400*first**3 + 1)*inv_m
    )
    first_target = 1 - BETA/2 + f1 + first_error/2

    # Divide the error by R and bound it by U/sqrt(R) + V + W*R.
    J = 32*level**2 + 8*level
    assert F(16, 15)*C*J <= 36*level**2
    U = PEAK*(F(1024, 6)*C**2*J/level + 24*C*level**2)*inv_sqrt
    V = PEAK*2*C*level*(1 + 300*J)*inv_m
    W = PEAK*(96*17*root_hi(level*inv_m, 2, bits)
              + (208*1024*A*level**3 + C)*inv_m)
    window = A*(1 + 8*1024*level**3)*inv_m
    bands = []
    for lo, hi in BANDS:
        f = record(level, lo)
        cost = common + f*(1 + log_hi(A/f))
        eta = F(0)
        if hi > 1:
            r = max(F(1), Q/(hi-1) - RHO)
            linear = U*root_hi(1/r, 2, bits) + V + RHO*W
            disc = linear**2 + 16*(1-RHO)*DELTA*W
            eta = max(2*root_hi(window, 2, bits),
                      (linear + root_hi(disc, 2, bits))/(4*(1-RHO))) + inv_m
            radius = 2*DELTA/eta + RHO
            if eta > F(1, 32) or 64*radius > m:
                return None
            assert 0 < eta and window <= eta**2/4 and 1 + eta/2 <= C
            assert U*root_hi(1/r, 2, bits) + V + W*radius < 2*(1-RHO)*eta
        tail_gap = root_hi(2*Q*DELTA*(1+eta)*cost, 2, bits)
        target = max(Q + eta + f, Q*(1+eta) + f + tail_gap)
        bands.append(Band(lo, hi, f, eta, cost, target))

    target = max(first_target, *(band.target for band in bands)) + inv_m
    if target + inv_m > F(9, 10):
        return None
    assert Q < target
    assert first_error < 2*(target - f1) - 2 + BETA
    for band in bands:
        z = target - band.fingerprint - Q*(1+band.eta)
        assert target - band.fingerprint >= Q + band.eta and z > 0
        assert band.cost < z*z / (2*Q*DELTA*(1+band.eta))
    threshold = ceil(Q*m*m)
    assert (threshold - 1) // Q < m*m <= threshold // Q <= 2*threshold
    return Certificate(target, first_error, f1, outer_cost, first_cost, bands)


def display(x, digits=8):
    x = F(x)
    with localcontext() as ctx:
        ctx.prec = digits
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def show(m, first, level, coeff, data, *, benchmark=False):
    assert coeff > 0 and data.target**2 <= Q*coeff**2
    worst = max(data.bands, key=lambda band: band.target)
    bits = m.bit_length()+47
    used = max(data.target, min(F(9, 10) - F(1, m),
                                coeff * (root_hi(Q, 2, bits) - F(1, 1 << bits))))
    assert data.target <= used and used**2 <= coeff**2*Q
    z = used - worst.fingerprint - Q*(1 + worst.eta)
    rate = z*z/(2*Q*DELTA*(1+worst.eta))
    if benchmark:
        cutoff = '2^342'
        assert ceil(Q*m*m) <= 2**342 < ceil(Q*(m+1)**2)
    else:
        assert m == 1 << (m.bit_length()-1)
        cutoff = f'ceil(q 2^{2*(m.bit_length()-1)})'
    print(f"N >= {cutoff}, c={coeff}")
    print(f"  L1={first}, L={level}, kappa={display(data.target, 24)}, "
          f"first error={display(data.first_error)}")
    print(f"  normalized log costs: outer {display(data.outer_cost)}, first {display(data.first_cost)}")
    print(f"  largest band target at [{worst.lower}, {worst.upper}], "
          f"f={display(worst.fingerprint)}, eta={display(worst.eta)}, "
          f"log cost={display(worst.cost)}, cost/rate at this c={display(worst.cost/rate)}")
    if benchmark:
        scale = 10**9
        c_num = ceil(coeff*scale)
        assert coeff == F(c_num, scale)
        assert F((c_num-1)**2, scale**2)*Q < data.target**2 <= coeff**2*Q
        print("  previous nine-place decimal fails the target comparison for these levels")


def old_cutoff():
    """Replay the sufficient tests of upper-slope §5 for the old 0.94 parameters."""
    gamma, eta = F(1, 400), F(1, 1600)
    radius = 2*DELTA/eta + RHO

    def ratios(b):
        m = 1 << b
        unit = 1 << 32
        n = m * unit**16
        for _ in range(4):
            n = isqrt(n)
        wlo, whi = F(n, unit), F(n+1, unit)
        assert wlo**16 <= m < whi**16
        log_lo, log_hi_old = b*F(69, 100), b*F(7, 10)

        assert 2/wlo**2 <= F(4, 5) and 2/wlo**4 + 1/wlo**18 + 8*log_hi_old/wlo**14 <= 2
        assert 72/wlo**2 <= F(1, 20) and 16 <= wlo**4
        assert wlo**4 >= 12 and 4/wlo**14 <= 6 and 39*6**3*2 <= 160**2
        assert 256/wlo**4 + 8*(601/wlo**12+8/wlo**2) + 7680/wlo**3 + 4800/wlo**2 < F(1, 4)
        assert F(4, 5) <= Q < Q+gamma <= 1-F(1, m) and (Q+gamma)**2 <= F('0.94')**2*Q
        assert wlo**2 >= 12 and 4*whi**4 <= m and F(4, m)+256/wlo**10 <= eta**2/4
        assert 48/wlo**2 <= gamma/4 and gamma - 48/wlo**2 >= eta
        assert 48 <= wlo**4 and 39*4**3*2 <= 80**2 and 1 <= radius <= F(m, 2)

        def grid_ratio(w, r):
            error = PEAK*(1536/w**4 + 8*r*(w**-14 + 3600*w**-10 + 8*w**-2)
                          + r*r*(7680*w**-7 + 6656*w**-10 + 2*w**-16))
            return error/(2*eta*(1-RHO)*r)

        def log_cost(w, log_m):
            return ((122 + F(105, 4)*log_m)/w**2
                    + (F(4, m) + 8*log_m/w**12)*(2*log_m))

        def tail(w):
            z = gamma - 48/w**2 - Q*eta
            assert z >= gamma/2
            return z*z / (2*Q*DELTA*(1+eta))

        return (max(grid_ratio(whi, r) for r in (1, radius)),
                max(grid_ratio(wlo, r) for r in (1, radius)),
                log_cost(whi, log_lo)/tail(whi), log_cost(wlo, log_hi_old)/tail(wlo))

    assert ratios(171)[0] > F('1.91') and ratios(171)[2] > 67
    assert ratios(178)[0] > 1 and ratios(179)[1] < 1
    assert ratios(222)[2] > 1 and ratios(223)[3] < 1
    print("Old 0.94 row at m=2^171 exceeds both budgets (grid >1.91x, count >67x).")
    print("Old grid test first passes at b=179 and the count at b=223 for integers b>=171.")


def small_cases():
    """Finite checks of the displacement count, triple matching and list pruning."""
    displacement_checks = 0
    for length in range(1, 14):
        points = range(1, length+1)
        for k in range(length+1):
            for seed in combinations(points, k):
                diffs = {v-u for u, v in combinations(seed, 2)}
                if len(diffs) != k*(k-1)//2:
                    continue
                signed = diffs | {-d for d in diffs}
                for x in points:
                    visible = sum(1-x <= d <= length-x for d in signed)
                    assert 2*visible >= 2*len(diffs)-k
                    if x not in seed:
                        triples = [{a, b, c} for a in seed for b in seed for c in seed
                                   if a+b == c+x]
                        assert len(triples) == sum(a-x in signed for a in seed)
                        degrees = Counter(u for support in triples for u in support)
                        assert max(degrees.values(), default=0) <= 4
                        used = set()
                        kept = 0
                        for support in triples:
                            if used.isdisjoint(support):
                                kept += 1
                                used.update(support)
                        assert 12*kept >= len(triples)
                    displacement_checks += 1

    lists = 0
    multiple = 0
    surviving_comparisons = 0
    for seed_mask in range(1, 2**7):
        S = {i for i in range(7) if seed_mask >> i & 1}
        sums = Counter(a+b for a in S for b in S)
        diffs = Counter(a-b for a in S for b in S if a != b)
        J = max(max(sums.values()), max(diffs.values(), default=0))
        rest = sorted(set(range(7))-S)
        for size in range(1, len(rest)+1):
            for outside in combinations(rest, size):
                B = set(outside)
                weights = Counter((s, x-s*a) for s in (-1, 1) for x in B for a in S)
                for H in range(1, size+2):
                    heavy = {g for g, w in weights.items() if w >= H}
                    maps = heavy | {(s, -s*c) for s, c in heavy}
                    lost = set()
                    chosen = {}
                    for x in B:
                        eligible = sorted((g for g in maps if g[0]*x+g[1] in S),
                                          key=lambda g: (-weights[g], g))
                        if eligible:
                            chosen[x] = eligible[0]
                        if len(eligible) > 1:
                            multiple += 1
                        for s, c in eligible[1:]:
                            lost.update((x, a) for a in S if s*a+c in B)
                    # Every listed comparison left at both ends uses the two chosen maps.
                    for x, (sign, shift) in chosen.items():
                        for a in S:
                            y, c = sign*a + shift, sign*x + shift
                            if y not in B or (x, a) == (y, c) or (x, a) in lost or (y, c) in lost:
                                continue
                            assert chosen[y] == (sign, -sign*shift)
                            surviving_comparisons += 1
                    charge = J * sum(min(weights[g], weights[t]) for g, t in combinations(maps, 2))
                    assert len(lost) <= charge
                    for K in (2, 16):
                        if (K-1)*H**2 >= K*size*J:
                            assert sum(weights[g] for g in heavy) <= K*size
                            assert H*charge <= 2*K**2*size**2*J
                    lists += 1
    assert multiple > 0 and surviving_comparisons > 0
    print(f"{displacement_checks} signed-window cases, {lists} lists, "
          f"{multiple} multiply-listed point occurrences, {surviving_comparisons} surviving comparisons")


def two_heavy_reflections():
    """A partial second image really discards fewer incidences than the whole outsider."""
    seed = [1 << j for j in range(32)]
    center = 3*seed[-1]
    outside = {center-a for a in seed} | {center+1-a for a in seed[:16]}
    weights = Counter((s, x-s*a) for s in (-1, 1) for x in outside for a in seed)
    H, J = 15, 2
    assert max(Counter(a+b for a in seed for b in seed).values()) == J
    assert len({b-a for a, b in combinations(seed, 2)}) == len(seed)*(len(seed)-1)//2
    assert H**2 >= 2*len(outside)*J
    heavy = {g: w for g, w in weights.items() if w >= H}
    assert heavy == {(-1, center): 32, (-1, center+1): 16}
    common = {x for x in outside if center-x in seed and center+1-x in seed}
    assert common == {center-1}
    removed = {(x, a) for x in common for a in seed if center+1-a in outside}
    assert len(removed) == 16
    print("Two heavy reflections of weights 32 and 16: 16 of the 32 incidences at their common point are discarded.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coefficient', type=F, help='give a finite cutoff for this rational coefficient')
    args = parser.parse_args()
    if not __debug__:
        parser.error('run with assertions enabled')
    assert F(69, 100) < small_log_bounds(F(2))[0] <= small_log_bounds(F(2))[1] < LOG2_HI
    assert DELTA == F(31099, 256000) and Q == F(224901, 256000)
    assert PEAK == 320*(F(5, 16) + F(11, 16*186))
    available = 1 + F(1, 13) - Q**2/2 + F(1, 4096)
    assert (Q-F(1, 1024))**2 > available*(1+F(9, 80))
    closest = F(ROWS[-1][-1])
    assert (closest - F(2, 10**20))**2 < Q < closest**2
    if args.coefficient is None:
        old_cutoff()
        small_cases()
        two_heavy_reflections()
        for b, first, level, c in ROWS:
            m = isqrt((2**342)//Q) if b == 171 else (1 << b)
            data = certificate(m, first, level)
            assert data is not None
            show(m, first, level, F(c), data, benchmark=(b == 171))
    else:
        c = args.coefficient
        if c <= 0 or c*c <= Q:
            parser.error('the coefficient must exceed sqrt(224901/256000)')
        b = 128
        while True:
            first = 1 << ((b-32)//3)
            level = 1 << ((b + b.bit_length()-1)//5 - 5)
            data = certificate(1 << b, first, level)
            if data is not None and data.target**2 <= Q*c*c:
                show(1 << b, first, level, c, data)
                break
            b += 32
