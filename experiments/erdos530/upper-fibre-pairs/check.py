"""Exact constants, exhaustive small cases and the grid certificates for the note on
one-shift pair systems {y, y+e} in the eight-block host.

Standard library only; every comparison that the note relies on is made with rationals.

Run:  python3 -B experiments/erdos530/upper-fibre-pairs/check.py
"""
import os
import sys
from fractions import Fraction as Q
from math import gcd, isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "upper-hosts"))
import check as hosts  # noqa: E402  (accepted host checker: block_extrema, not copied)

DELETION = [Q(d, 100) for d in (55, 62, 30, 53, 62, 64, 28, 46)]
BETA_SQ = Q(9, 32)                      # beta = 3/(4 sqrt 2)
GRID = 64


def sqrt_bounds(value, scale=10**12):
    """Rational enclosure of the square root of a nonnegative rational."""
    low = Q(isqrt(value.numerator * scale**2 // value.denominator), scale)
    high = low if low**2 == value else low + Q(1, scale)
    assert low**2 <= value <= high**2
    return low, high


def between(value_sq, low, high):
    """low < sqrt(value_sq) < high, exactly."""
    return Q(low) ** 2 < value_sq < Q(high) ** 2


# ---------------------------------------------------------------------------
# Pair systems: exact test that every transversal is Sidon
# ---------------------------------------------------------------------------

def transversal_violation(xs, e):
    """Return a witness (p, p', r, r') of a non-Sidon transversal of the fibres {y, y+e}, y in xs,
    or None.  A transversal fails exactly when two different unordered pairs of options have the
    same sum and their union contains no two distinct options of one fibre."""
    fibre = {}
    for y in xs:
        assert y not in fibre and y + e not in fibre, "fibres must be disjoint"
        fibre[y] = y
        fibre[y + e] = y
    options = sorted(fibre)
    by_sum = {}
    for i, p in enumerate(options):
        for r in options[i:]:
            if p != r and fibre[p] == fibre[r]:
                continue
            by_sum.setdefault(p + r, []).append((p, r))
    for pairs in by_sum.values():
        for i, first in enumerate(pairs):
            for second in pairs[i + 1:]:
                points = set(first) | set(second)
                if len({fibre[p] for p in points}) == len(points):
                    return first + second
    return None


def enumerate_systems(span, e):
    """All pair systems with shift e, min X = 0 and max X + e <= span - 1, by depth-first search.
    Yields sorted tuples X (the empty system is omitted)."""
    out = []

    def conflict(first, second, fibre):
        points = set(first) | set(second)
        return len({fibre[p] for p in points}) == len(points)

    def extend(xs, fibre, by_sum, start):
        out.append(tuple(xs))
        for y in range(start, span - e):
            if y in fibre or y + e in fibre or y - e in fibre and fibre[y - e] == y - e:
                continue
            fibre[y] = y
            fibre[y + e] = y
            new_pairs = []
            for p in (y, y + e):
                for r in list(fibre):
                    if r in (y, y + e):
                        continue
                    new_pairs.append((r, p))
                new_pairs.append((p, p))
            ok = True
            added = []
            for pair in new_pairs:
                bucket = by_sum.setdefault(pair[0] + pair[1], [])
                if any(conflict(pair, old, fibre) for old in bucket):
                    ok = False
                    break
                bucket.append(pair)
                added.append(pair)
            if ok:
                xs.append(y)
                extend(xs, fibre, by_sum, y + 1)
                xs.pop()
            for pair in added:
                by_sum[pair[0] + pair[1]].remove(pair)
            del fibre[y], fibre[y + e]

    fibre = {0: 0, e: 0}
    by_sum = {0: [(0, 0)], 2 * e: [(e, e)]}
    if e < span:
        extend([0], fibre, by_sum, 1)
    return out


def coincidences(xs, e):
    """(#{t in D: t-e in D}, #{t in D: t-2e in D}, #{d in D+: d+e in D+}, #{d in D+: d+2e in D+})
    for D = X - X and D+ its positive part."""
    diff = {a - b for a in xs for b in xs}
    pos = {t for t in diff if t > 0}
    return (sum(t - e in diff for t in diff), sum(t - 2 * e in diff for t in diff),
            sum(d + e in pos for d in pos), sum(d + 2 * e in pos for d in pos))


def check_coincidence_lemma(xs, e):
    n = len(xs)
    c_e, c_2e, pos_e, pos_2e = coincidences(xs, e)
    assert c_e <= 2 * n and c_2e <= 2 * n, (xs, e)
    assert pos_e <= max(n - 2, 0) and pos_2e <= max(n - 2, 0), (xs, e)
    return pos_e, pos_2e


def window_sum(xs, e, u):
    """sum_z (a_{z-e} + a_z + a_{z+e})^2 for a_z = |X cap [z, z+u)|."""
    lo, hi = min(xs) - e - u, max(xs) + e + 1
    mark = [0] * (hi - lo + 2 * e + 2 * u + 2)
    base = lo - e - u
    for x in xs:
        mark[x - base] = 1
    prefix = [0]
    for v in mark:
        prefix.append(prefix[-1] + v)

    def a(z):
        i = z - base
        if i + u <= 0 or i >= len(mark):
            return 0
        return prefix[min(i + u, len(mark))] - prefix[max(i, 0)]

    return sum((a(z - e) + a(z) + a(z + e)) ** 2 for z in range(lo, hi + 1))


def check_window_inequality(xs, e, u):
    total = window_sum(xs, e, u)
    assert total <= 3 * u * u + 27 * len(xs) * u, (xs, e, u)
    return Q(total, 3 * u * u)


# ---------------------------------------------------------------------------
# Explicit Sidon sets
# ---------------------------------------------------------------------------

def primitive_root(p):
    for g in range(2, p):
        if len({pow(g, i, p) for i in range(1, p)}) == p - 1:
            return g
    raise ValueError(p)


def ruzsa(p):
    """Ruzsa's Sidon set modulo p(p-1): x = i mod (p-1), x = g^i mod p."""
    g = primitive_root(p)
    out = []
    for i in range(1, p):
        target = pow(g, i, p)
        out.append(next(x for x in range(i, p * (p - 1), p - 1) if x % p == target))
    assert len({(a + b) % (p * (p - 1)) for j, a in enumerate(out) for b in out[j:]}) == p * (p - 1) // 2
    return sorted(out)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_constants():
    d = DELETION
    assert sum(d) / 8 == Q(1, 2)                                 # host density 1/2
    assert between(BETA_SQ, "0.53033", "0.53034")
    # (b): all template sizes, the accepted table of the host note.
    _, (two_j, at) = hosts.block_extrema(tuple(d))   # recomputed by the accepted host checker
    assert (two_j, at) == (Q(13822219, 25000000), Q(3, 4))
    j_max = two_j / 2
    assert j_max == Q(13822219, 50000000)
    assert between(j_max, "0.52577", "0.52578")
    margin = sqrt_bounds(BETA_SQ)[0] - sqrt_bounds(j_max)[1]
    assert Q("0.00455") < margin < Q("0.00456")
    # (c): adjacent pairs (and every e = o(M)): sum_i (1 - d_i^2)^2 / 24.
    second = sum((1 - x * x) ** 2 for x in d)
    assert second == Q("4.40913106")
    assert between(second / 24, "0.42861", "0.42862")
    # e = M/2: weights 1 - d_i d_{i+4} on the first four blocks.
    half = [1 - d[i] * d[i + 4] for i in range(4)]
    assert between(sum(w * w for w in half) / 8, "0.52547", "0.52548")
    # ... while a dense template modulo M/2 (equidistributed, n = m / sqrt 2) has mean
    # (m / sqrt 2) * average weight:
    dense_sq = (sum(half) / 4) ** 2 / 2
    assert between(dense_sq, "0.51873", "0.51874")
    # Unstructured pairing of blocks (0,1), (3,4), (5,7) with singles 2 and 6 (not a one-shift system).
    free = [1 - d[0] * d[1], 1 - d[3] * d[4], 1 - d[5] * d[7], 1 - d[2], 1 - d[6]]
    assert between(sum(w * w for w in free) / 8, "0.5467", "0.5468")
    assert sum(w * w for w in free) / 8 > BETA_SQ
    # n-bounds: (M + e)/3 against M - e cross at e = M/2, value M/2.
    assert Q(1 + Q(1, 2), 3) == 1 - Q(1, 2) == Q(1, 2)
    print("constants: beta = 0.53033.., sqrt(J_max) = 0.52577.. (margin 0.00455..), adjacent pairs 0.42861..,")
    print("           e = M/2 weighted bound 0.52547.., dense template modulo M/2 0.51873.., unstructured pairing 0.5467..")


def check_adjacent_table(limit=40):
    systems = enumerate_systems(limit, 1)
    print(f"adjacent pairs (e = 1), all {len(systems)} systems with min X = 0 and span <= {limit}:")
    for xs in systems:
        assert transversal_violation(xs, 1) is None
        check_coincidence_lemma(xs, 1)
    print("  M   max n  optimal systems (min X = 0)   max #{d: d+1 in D+}   max #{d: d+2 in D+}   example")
    first_m = {}
    for m_size in range(2, limit + 1):
        fit = [xs for xs in systems if xs[-1] + 2 <= m_size]
        best = max(len(xs) for xs in fit)
        opt = [xs for xs in fit if len(xs) == best]
        stats = [coincidences(xs, 1)[2:] for xs in opt]
        first_m.setdefault(best, m_size)
        print(f"  {m_size:2d}  {best:5d}  {len(opt):27d}   {max(s[0] for s in stats):19d}   "
              f"{max(s[1] for s in stats):19d}   {opt[0]}")
    print("  first M with max n = k:", first_m)
    return first_m


def check_first_four_fibres():
    """Direct enumeration, independent of enumerate_systems: four adjacent fibres fit in I_17, not I_16."""
    from itertools import combinations, product

    def sidon(values):
        sums = {a + b for i, a in enumerate(values) for b in values[i:]}
        return len(sums) == len(values) * (len(values) + 1) // 2

    found = {}
    for size in (16, 17):
        found[size] = [xs for xs in combinations(range(size - 1), 4)
                       if all(b - a != 1 for a in xs for b in xs)
                       and all(sidon([x + s for x, s in zip(xs, eps)]) for eps in product((0, 1), repeat=4))]
    assert found[16] == [] and found[17] == [(0, 2, 10, 15), (0, 5, 13, 15)]
    print("direct enumeration: no four adjacent fibres in I_16; in I_17 exactly", found[17])


def check_small_general(limit=22):
    count = 0
    worst = Q(0)
    for e in range(1, limit):
        for xs in enumerate_systems(limit, e):
            assert transversal_violation(xs, e) is None
            check_coincidence_lemma(xs, e)
            for u in (1, 2, 5):
                worst = max(worst, check_window_inequality(xs, e, u) / (1 + Q(9 * len(xs), u)))
            count += 1
    print(f"all {count} pair systems with min X = 0, span <= {limit}, every shift e: coincidence lemma and "
          f"window inequality hold (largest lhs/rhs {float(worst):.3f})")


def check_explicit_families():
    # Brute-force comparison of the pairwise criterion with all 2^n transversals on a small case.
    def sidon(values):
        sums = {a + b for i, a in enumerate(values) for b in values[i:]}
        return len(sums) == len(values) * (len(values) + 1) // 2

    for xs, e in (((0, 3, 12, 21), 1), ((0, 2, 7), 1), ((0, 1, 5), 3), ((0, 4, 5, 11), 2)):
        brute = all(sidon([x + e * ((mask >> i) & 1) for i, x in enumerate(xs)])
                    for mask in range(1 << len(xs)))
        assert brute == (transversal_violation(xs, e) is None), (xs, e)

    for p in (31, 61, 101):
        base = ruzsa(p)
        period = p * (p - 1)
        # digit systems: X = 3B, e = 1
        xs = [3 * r for r in base]
        assert transversal_violation(xs, 1) is None
        pos = check_coincidence_lemma(xs, 1)
        u = max(1, round((3 * period) ** 0.75))
        r1 = check_window_inequality(xs, 1, u)
        # template modulo M/2: X = B in [0, period), e = period, M = 2 period
        assert transversal_violation(base, period) is None
        check_coincidence_lemma(base, period)
        r2 = check_window_inequality(base, period, max(1, round((2 * period) ** 0.75)))
        # Means of the two systems in the host.  Finite values, printed only: the bounds of Corollary 6 and
        # Theorem 7 carry an o(m) term, and thirty labels fluctuate by more than the margins.
        def mean_sq_over_m(points, e, size):
            mu = sum(1 - DELETION[8 * y // size] * DELETION[8 * (y + e) // size] for y in points)
            return mu * mu / size
        digit_mean = mean_sq_over_m(xs, 1, 3 * period)
        half_mean = mean_sq_over_m(base, period, 2 * period)
        print(f"   means / m: digits {float(sqrt_bounds(digit_mean)[1]):.5f} (bound 0.42862), "
              f"template mod M/2 {float(sqrt_bounds(half_mean)[1]):.5f} (limit for dense templates 0.51873, bound 0.52548)")
        print(f"Ruzsa p = {p}: digits 3r, 3r+1 (n = {len(xs)}, n^2/(M/3) = {len(xs)**2 / period:.3f}; "
              f"coincidences {pos}; sum b^2/(3u^2) = {float(r1):.3f}); "
              f"template mod M/2 (n^2/(M/2) = {len(base)**2 / period:.3f}; sum b^2/(3u^2) = {float(r2):.3f})")


def ruzsa_fast(p):
    """The same set by the Chinese remainder theorem; the Sidon property is verified only for p <= 1100."""
    factors, rest, f = [], p - 1, 2
    while f * f <= rest:
        if rest % f == 0:
            factors.append(f)
            while rest % f == 0:
                rest //= f
        f += 1
    if rest > 1:
        factors.append(rest)
    g = next(g for g in range(2, p) if all(pow(g, (p - 1) // f, p) != 1 for f in factors))
    period = p * (p - 1)
    out = sorted((i * p - pow(g, i, p) * (p - 1)) % period for i in range(1, p))
    if p <= 1100:
        assert len({(a + b) % period for j, a in enumerate(out) for b in out[j:]}) == p * (p - 1) // 2
    return out


def check_finite_sizes():
    """The o(m) terms are slow: means of the two extremal families along growing Ruzsa sets."""
    assert ruzsa_fast(31) == ruzsa(31)
    digit_limit = (1 - sum(x * x for x in DELETION) / 8) ** 2 / 3
    assert between(digit_limit, "0.42277", "0.42278")
    print("finite sizes (Ruzsa sets; Sidon property recomputed for p <= 1100, Ruzsa's theorem beyond):")
    print("       p   labels per quarter of [0, M/2)      template mod M/2: mean/m   digits: mean/m")
    last = None
    for p in (31, 101, 211, 1009, 5003, 30011, 100003):
        base = ruzsa_fast(p)
        period = p * (p - 1)
        quarters = [0] * 4
        for y in base:
            quarters[4 * y // period] += 1
        half = sum(1 - DELETION[4 * y // period] * DELETION[4 + 4 * y // period] for y in base)
        digit = sum(1 - DELETION[8 * (3 * y) // (3 * period)] * DELETION[8 * (3 * y + 1) // (3 * period)]
                    for y in base)
        last = (half * half / (2 * period), digit * digit / (3 * period))
        print(f"  {p:6d}   {str([round(c / (p - 1), 3) for c in quarters]):32s}   "
              f"{float(sqrt_bounds(last[0])[1]):.5f}                    {float(sqrt_bounds(last[1])[1]):.5f}")
    # At the largest size both are within 0.001 of their limits 0.51873 and 0.42277, and below the bounds.
    assert between(last[0], "0.5177", "0.5197") and between(last[1], "0.4217", "0.4237")
    print("  limits: 0.51873 and 0.42277; bounds: 0.52548 and 0.42862; beta = 0.53033")


# ---------------------------------------------------------------------------
# (d): certificates on the grid e = q M / 64
# ---------------------------------------------------------------------------

def weights(q, grid=GRID):
    d = [DELETION[8 * i // grid] for i in range(grid)]
    return [1 - d[i] * d[i + q] for i in range(grid - q)]


def split_certificate(q, grid=GRID):
    """W = w/3 on the three translates; exact and optimal when they do not overlap (2q >= grid)."""
    w = weights(q, grid)
    cert = [Q(0)] * (grid + q)                       # index j + q for cell j in [-q, grid)
    for i, wi in enumerate(w):
        for j in (i, i + q, i + 2 * q):
            cert[j] += wi / 3
    return cert


def numeric_certificate(q, grid=GRID, sweeps=4000, digits=10**9):
    """Dual coordinate ascent for  min sum W^2  s.t.  W[i-q] + W[i] + W[i+q] >= w_i,  then rounded."""
    w = [float(x) for x in weights(q, grid)]
    cert = [0.0] * (grid + q)
    lam = [0.0] * len(w)
    for _ in range(sweeps):
        worst = 0.0
        for i, wi in enumerate(w):
            res = wi - (cert[i] + cert[i + q] + cert[i + 2 * q])
            new = max(0.0, lam[i] + 2 * res / 3)
            step = new - lam[i]
            if step:
                lam[i] = new
                for j in (i, i + q, i + 2 * q):
                    cert[j] += step / 2
            worst = max(worst, abs(step))
        if worst < 1e-13:
            break
    return [Q(round(x * digits), digits) for x in cert]


def certified_bound_sq(q, cert, grid=GRID):
    """Scale the candidate to feasibility; return the exact value 3 sum W^2 / grid."""
    w = weights(q, grid)
    scale = Q(1)
    for i, wi in enumerate(w):
        cover = cert[i] + cert[i + q] + cert[i + 2 * q]
        assert cover > 0
        scale = max(scale, wi / cover)
    cert = [scale * x for x in cert]
    for i, wi in enumerate(w):
        assert cert[i] + cert[i + q] + cert[i + 2 * q] >= wi
    assert all(0 <= x <= 1 for x in cert)            # as Theorem 5 requires
    return 3 * sum(x * x for x in cert) / grid


def check_grid(grid=GRID, verbose=True):
    if verbose:
        print(f"(d) grid e = q M/{grid}.  Constraint used: W(y-e) + W(y) + W(y+e) >= 1 - d(y) d(y+e) on [0, M-e);")
        print("    then mean <= (sqrt(3 sum W^2 / M) + o(1)) m (Theorem D).  'free' is sqrt(sum_y w(y)^2 / M).")
        print("    q   certified bound   free bound   below beta")
    best = (Q(0), None)
    for q in range(1, grid):
        w = weights(q, grid)
        free_sq = sum(x * x for x in w) / grid
        value = certified_bound_sq(q, split_certificate(q, grid), grid)
        if 2 * q >= grid:
            assert value == free_sq                  # the certificate reproduces the free bound exactly
        else:
            value = min(value, certified_bound_sq(q, numeric_certificate(q, grid), grid))
        assert value <= free_sq and value < BETA_SQ, q
        if grid == 64:
            assert (free_sq > BETA_SQ) == (q <= 31), q
        best = max(best, (value, q))
        if verbose:
            print(f"   {q:2d}   {float(sqrt_bounds(value)[1]):.5f}           {float(sqrt_bounds(free_sq)[1]):.5f}      yes")
    value, q = best
    print(f"(d) grid {grid}: maximum certified bound {float(sqrt_bounds(value)[1]):.5f} m at q = {q} "
          f"(e = {Q(q, grid)} M); beta = 0.53033.  No shift on the grid reaches beta m.")
    return value, q


def check_large_shifts():
    """For e >= M/2 the free bound is piecewise affine in e/M with breakpoints in (1/8)Z."""
    values = []
    for eighth in range(4, 8):
        w = weights(8 * eighth, 64)
        values.append(sum(x * x for x in w) / 64)
    assert values == sorted(values, reverse=True) and values[0] < BETA_SQ
    assert between(values[0], "0.52547", "0.52548")
    print("e >= M/2: free bound at e/M = 4/8, 5/8, 6/8, 7/8:",
          ", ".join(f"{float(sqrt_bounds(v)[1]):.5f}" for v in values), "(maximum at e = M/2)")


# ---------------------------------------------------------------------------
# Every shift: breakpoints of the piecewise affine optimum, and small shifts
# ---------------------------------------------------------------------------

def small_shift_cost(theta):
    """Exact value 3 * int W^2 of the certificate W(z) = (1 - D(z)^2)/3, D(z) the least deletion
    probability within 2 theta of z, valid for 4 theta <= 1/8 (Proposition D3)."""
    d = DELETION
    assert 32 * theta <= 1
    total = sum((1 - x * x) ** 2 for x in d) / 8
    for lo, hi in zip(d, d[1:]):
        small, large = min(lo, hi), max(lo, hi)
        total += 2 * theta * ((1 - small**2) ** 2 - (1 - large**2) ** 2)
    total += theta * (1 - d[0] ** 2) ** 2
    return total / 3


def shift_breakpoints(theta_min, theta_max=Q(1, 2)):
    """All k/(8 j), 1 <= k <= 8, in [theta_min, theta_max], for j up to ceil(1/theta_min) + 1."""
    top = -(-theta_min.denominator // theta_min.numerator) + 1
    out = {theta_min, theta_max}
    for j in range(1, top + 1):
        for k in range(1, 9):
            t = Q(k, 8 * j)
            if theta_min <= t <= theta_max:
                out.add(t)
    return sorted(out)


def check_all_shifts(theta_min=Q(1, 40)):
    assert small_shift_cost(theta_min) < BETA_SQ
    assert small_shift_cost(Q(0)) == sum((1 - x * x) ** 2 for x in DELETION) / 24
    points = shift_breakpoints(theta_min)
    worst = (Q(0), None)
    below_half = (Q(0), None)
    for t in points:
        grid = 8 * t.denominator // gcd(8, t.denominator)
        q = int(t * grid)
        value = certified_bound_sq(q, split_certificate(q, grid), grid)
        if 2 * q < grid:
            value = min(value, certified_bound_sq(q, numeric_certificate(q, grid), grid))
            below_half = max(below_half, (value, t))
        assert value < BETA_SQ, t
        worst = max(worst, (value, t))
    print(f"every shift: {len(points)} breakpoints k/(8j) in [{theta_min}, 1/2]; largest certified bound "
          f"{float(sqrt_bounds(worst[0])[1]):.5f} at e/M = {worst[1]}; largest below 1/2: "
          f"{float(sqrt_bounds(below_half[0])[1]):.5f} at e/M = {below_half[1]}; "
          f"small shifts e/M <= {theta_min}: {float(sqrt_bounds(small_shift_cost(theta_min))[1]):.5f}")
    return worst


def shift_value(t):
    """Certified upper bound for V(t) on the grid lcm(8, denominator of t)."""
    grid = 8 * t.denominator // gcd(8, t.denominator)
    q = int(t * grid)
    value = certified_bound_sq(q, split_certificate(q, grid), grid)
    if 2 * q < grid:
        value = min(value, certified_bound_sq(q, numeric_certificate(q, grid), grid))
    return value


def check_affine_pieces(theta_from=Q(1, 5)):
    """Numerical test of Lemma 7a: at the midpoint of consecutive breakpoints the optimum is the
    average of the two ends (the certificates are optimal up to the rounding, here 1e-6)."""
    points = [t for t in shift_breakpoints(Q(1, 40), Q(7, 8)) if t >= theta_from]
    points += [Q(k, 8) for k in (5, 6, 7) if Q(k, 8) not in points]
    points = sorted(set(points))
    worst = Q(0)
    for a, b in zip(points, points[1:]):
        gap = shift_value((a + b) / 2) - (shift_value(a) + shift_value(b)) / 2
        worst = max(worst, abs(gap))
    assert worst < Q(1, 10**6), float(worst)
    print(f"Lemma 7a, numerically: on the {len(points) - 1} intervals between consecutive breakpoints in "
          f"[{theta_from}, 7/8] the midpoint value is the mean of the end values (largest gap {float(worst):.1e})")


def main():
    check_constants()
    first_m = check_adjacent_table(40)
    check_first_four_fibres()
    assert (first_m[2], first_m[3], first_m[4], first_m[5]) == (4, 9, 17, 30)
    check_small_general(22)
    check_explicit_families()
    check_finite_sizes()
    value, q = check_grid(GRID)
    assert q == GRID // 2 and between(value, "0.52547", "0.52548")
    if "--fine" in sys.argv:
        for grid in (128, 256):
            v, qq = check_grid(grid, verbose=False)
            assert 2 * qq == grid and v == value
    check_large_shifts()
    worst = check_all_shifts()
    check_affine_pieces()
    assert worst[1] == Q(1, 2) and worst[0] == value
    print("first M reaching n = 4, 5 for adjacent pairs:", first_m.get(4), first_m.get(5))
    print("all checks passed")


if __name__ == "__main__":
    main()
