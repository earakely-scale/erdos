"""Exact checks for the visible-pair divisibility sieve (standard library only).

Run from the repository root:  python3 -ISB experiments/erdos530/lower-visible-pairs/check.py
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, isqrt, pi, sqrt
from pathlib import Path
from random import Random
from runpy import run_path

EXPERIMENTS = Path(__file__).resolve().parents[1]


# ---------------------------------------------------------------- sieve side
def denominators(points, a, c):
    """Reduced denominators of (b-a)/(c-a) over points b strictly between a and c."""
    d = c - a
    return {d // gcd(b - a, d) for b in points if a < b < c}


def multiples_density(qs):
    """Density of the integers divisible by at least one q in qs (inclusion-exclusion)."""
    qs = sorted(set(qs))
    # drop q that are multiples of a smaller member; they add nothing
    base = [q for i, q in enumerate(qs) if not any(q % r == 0 for r in qs[:i])]
    total = F(0)
    for size in range(1, len(base) + 1):
        for subset in combinations(base, size):
            l = 1
            for q in subset:
                l = l * q // gcd(l, q)
            total += F((-1) ** (size + 1), l)
    return total


def sieve_weight(points, a, c):
    """w_ac: fraction of windings u mod d divisible by some q in Q_ac (direct count)."""
    d = c - a
    qs = denominators(points, a, c)
    return F(sum(any(u % q == 0 for q in qs) for u in range(d)), d)


def sieve_total(points):
    pts = sorted(points)
    return sum((sieve_weight(pts, a, c) for a, c in combinations(pts, 2)), F(0))


def sieve_bound(points, h):
    n = len(points)
    return n * h - h * h * (comb(n, 2) - sieve_total(points))


# ---------------------------------------------------------------- exact integration
def arc_cuts(points, h):
    cuts = {F(0), F(1)}
    diffs = {abs(x - y) for x, y in combinations(points, 2)}
    for e in diffs:
        for shift in (F(0), h % 1, (1 - h) % 1):
            cuts.update((k + shift) / e for k in range(e))
    return sorted(cuts)


def occupation(points, h):
    """Pr(R>0): integrate over the slope the circular-gap measure of the translations."""
    integral = F(0)
    cuts = arc_cuts(points, h)
    for left, right in zip(cuts, cuts[1:]):
        mid = (left + right) / 2
        angles = sorted(a * mid % 1 for a in points)
        gaps = [y - x for x, y in zip(angles, angles[1:])]
        gaps.append(1 + angles[0] - angles[-1])
        integral += (right - left) * sum(min(h, g) for g in gaps)
    return integral


def arc(start, h):
    """Translations t with start + t mod 1 in [0,h): t in [-start, -start+h) mod 1."""
    s = (-start) % 1
    e = s + h
    if h >= 1:
        return [(F(0), F(1))]
    if e <= 1:
        return [(s, e)]
    return [(s, F(1)), (F(0), e - 1)]


def intersect(xs, ys):
    out = []
    for a0, a1 in xs:
        for b0, b1 in ys:
            lo, hi = max(a0, b0), min(a1, b1)
            if lo < hi:
                out.append((lo, hi))
    return out


def subtract(xs, ys):
    for b0, b1 in ys:
        nxt = []
        for a0, a1 in xs:
            if b1 <= a0 or a1 <= b0:
                nxt.append((a0, a1))
                continue
            if a0 < b0:
                nxt.append((a0, b0))
            if b1 < a1:
                nxt.append((b1, a1))
        xs = nxt
    return xs


def measure(xs):
    return sum((b - a for a, b in xs), F(0))


def visible_measure(points, a, c, theta, h):
    """t-measure of {a, c hit and no point of A strictly between them hit}."""
    both = intersect(arc(a * theta % 1, h), arc(c * theta % 1, h))
    for b in points:
        if a < b < c:
            both = subtract(both, arc(b * theta % 1, h))
    return measure(both)


def visible_probability(points, a, c, h):
    """Pr(a and c hit, no intermediate hit), by exact slope integration."""
    sub = [x for x in points if a <= x <= c]
    cuts = arc_cuts(sub, h)
    total = F(0)
    for left, right in zip(cuts, cuts[1:]):
        total += (right - left) * visible_measure(sub, a, c, (left + right) / 2, h)
    return total


# ---------------------------------------------------------------- checks
def check_identity_and_sieve(accepted):
    rng = Random(530)
    inputs = [tuple(range(n)) for n in range(2, 8)]
    inputs += [(0, 1, 3), (0, 1, 3, 4, 9, 10, 12, 13), (0, 3, 7, 11), (0, 1, 4, 6), (0, 2, 3, 7, 11)]
    while len(inputs) < 60:
        k = rng.randint(3, 6)
        inputs.append(tuple(sorted(rng.sample(range(16), k))))
    widths = [F(1, 2 * m) for m in (1, 2, 3, 5, 8)] + [F(2, 7), F(3, 5), F(9, 10)]
    identities = equalities = strict = wide = pairs_checked = 0
    for pts in inputs:
        n, diam = len(pts), pts[-1] - pts[0]
        for h in widths:
            occ = occupation(pts, h)
            vis = {}
            for a, c in combinations(pts, 2):
                vis[a, c] = visible_probability(pts, a, c, h)
                w = sieve_weight(pts, a, c)
                assert vis[a, c] <= h * h * (1 - w)
                if (c - a) * h <= 1:
                    assert vis[a, c] == h * h * (1 - w)
                pairs_checked += 1
            # 1_{R>0} = R - #(consecutive hit pairs in index order)
            assert occ == n * h - sum(vis.values())
            identities += 1
            bound = sieve_bound(pts, h)
            assert occ >= bound
            if diam * h <= 1:
                assert occ == bound
                equalities += 1
            else:
                wide += 1
                strict += occ > bound
            if h.denominator % 2 == 0 and h.numerator == 1:
                m = h.denominator // 2
                assert occ == accepted["occupied_exact"](pts, m) / m
    assert sieve_weight((0, 1, 3), 0, 3) == F(1, 3)
    assert multiples_density({2, 3}) == F(2, 3)
    assert occupation((0, 1, 3), F(1, 2)) > sieve_bound((0, 1, 3), F(1, 2))
    print(f"{identities} occupation identities and {pairs_checked} pair bounds hold exactly; "
          f"{equalities} equalities at diam*h<=1; strict in {strict} of {wide} cases beyond.")
    print(f"A=(0,1,3): w=1/3; h=1/2: occupation {occupation((0, 1, 3), F(1, 2))} > sieve "
          f"{sieve_bound((0, 1, 3), F(1, 2))}.")


def check_windings():
    """Divisible windings force an intermediate hit; windings are uniform given both ends."""
    cases = 0
    for pts in [(0, 1, 3), (0, 2, 3, 6), (0, 1, 4, 6), (0, 3, 4, 5, 12), tuple(range(7))]:
        for h in (F(1, 2), F(1, 5), F(1, 9), F(2, 15)):
            for a, c in combinations(pts, 2):
                d = c - a
                qs = denominators(pts, a, c)
                sub = [x for x in pts if a <= x <= c]
                cuts = arc_cuts(sub, h)
                mass = [F(0)] * d
                for left, right in zip(cuts, cuts[1:]):
                    mid = (left + right) / 2
                    both = measure(intersect(arc(a * mid % 1, h), arc(c * mid % 1, h)))
                    if both == 0:
                        continue
                    u = round(d * mid)
                    assert abs(d * mid - u) < h
                    u %= d
                    mass[u] += (right - left) * both
                    if any(u % q == 0 for q in qs):
                        assert visible_measure(sub, a, c, mid, h) == 0
                    elif all(q * h <= 1 for q in qs):
                        assert visible_measure(sub, a, c, mid, h) == both
                    cases += 1
                assert all(x == h * h / d for x in mass)
    print(f"{cases} slope cells: divisible windings force a hit, windings uniform h^2/d.")


def totient(d):
    return sum(gcd(i, d) == 1 for i in range(1, d + 1))


def check_intervals():
    for n in range(2, 13):
        pts = tuple(range(n))
        W = sieve_total(pts)
        assert W == sum((n - d) * (1 - F(totient(d), d)) for d in range(1, n))
        for a, c in combinations(pts, 2):
            assert sieve_weight(pts, a, c) == 1 - F(totient(c - a), c - a)
        h = F(1, n - 1) if n > 1 else F(1)
        assert occupation(pts, h) == sieve_bound(pts, h)
    assert occupation(tuple(range(4)), F(1, 6)) == F(29, 54) == sieve_bound(tuple(range(4)), F(1, 6))
    # Limit: sum_{d<n}(n-d)phi(d)/d ~ 3n^2/pi^2, so omega = W/n^2 -> (1-6/pi^2)/2.
    n = 3000
    phi = list(range(n + 1))
    for p in range(2, n + 1):
        if phi[p] == p:
            for k in range(p, n + 1, p):
                phi[k] -= phi[k] // p
    s = sum((n - d) * phi[d] / d for d in range(1, n))
    omega = (comb(n, 2) - s) / n**2
    assert abs(omega - (1 - 6 / pi**2) / 2) < 2e-3
    c0 = 2 / (3 * sqrt(3))
    lam = 2 / 3
    assert abs((sqrt(3) / 2) * (lam - 3 * lam**2 / pi**2) - c0 * (1 + (1 - 6 / pi**2) / 2)) < 1e-12
    print(f"Intervals: w_ac = 1 - phi(d)/d exactly; 29/54 at n=4, h=1/6; omega({n}) = {omega:.5f}"
          f" vs (1-6/pi^2)/2 = {(1 - 6 / pi**2) / 2:.5f}.")
    print(f"Interval certificate at lambda=2/3: {(sqrt(3) / 2) * (lam - 3 * lam**2 / pi**2):.5f}; "
          f"optimized c0*pi/sqrt(6) = {c0 * pi / sqrt(6):.5f}; c0 = {c0:.5f}.")


def three_aps(pts):
    s = set(pts)
    return sum(1 for a, c in combinations(pts, 2) if (a + c) % 2 == 0 and (a + c) // 2 in s)


def digit_set(r):
    return tuple(sorted(sum(3**i for i in range(r) if x >> i & 1) for x in range(2**r)))


def energy(pts):
    counts = {}
    for x in pts:
        for y in pts:
            counts[x + y] = counts.get(x + y, 0) + 1
    return sum(v * v for v in counts.values())


def check_midpoints_and_ap_free():
    rng = Random(7)
    for _ in range(200):
        pts = tuple(sorted(rng.sample(range(40), rng.randint(3, 10))))
        W = sieve_total(pts)
        assert W >= F(three_aps(pts), 2)
    c0 = 2 / (3 * sqrt(3))
    rows = []
    for r in range(2, 7):
        pts = digit_set(r)
        n = len(pts)
        assert three_aps(pts) == 0
        assert energy(pts) == 6**r
        W = sieve_total(pts)
        rows.append((r, n, float(W / n**2)))
        if r == 3:
            h = F(1, pts[-1])
            occ = occupation(pts, h)
            assert occ == sieve_bound(pts, h)
            two = n * h - comb(n, 2) * h * h
            print(f"AP-free {pts}: W = {W}, exact occupation at h=1/13 is {occ}, "
                  f"surplus over two moments {occ - two} = h^2 W.")
            assert occ - two == h * h * W > 0
    print("Base-3 digit sets (AP-free, E=6^r): omega=W/n^2 = "
          + ", ".join(f"r={r}: {om:.4f}" for r, _, om in rows))
    print(f"Coefficient c0(1+omega) at m~3n/4: identical to the midpoint surplus when only q=2 "
          f"occurs (c0/2 = 1/(3 sqrt 3) = {c0 / 2:.5f}).")


def ratio_count(pts, p, q):
    """#{(a,b,c) in A^3 : q(b-a) = p(c-a)}, i.e. (q-p)a + pc = qb."""
    s = set(pts)
    total = 0
    for a in pts:
        for c in pts:
            num = (q - p) * a + p * c
            if num % q == 0 and num // q in s:
                total += 1
    return total


def check_energy_estimate():
    rng = Random(11)
    checks = 0
    for trial in range(25):
        size = rng.randint(6, 14)
        pts = tuple(sorted(rng.sample(range(rng.choice((30, 60, 200))), size)))
        n, E = len(pts), energy(pts)
        pairs = list(combinations(pts, 2))
        for q in range(2, 9):
            total = 0
            for p in range(1, q):
                if gcd(p, q) == 1:
                    N = ratio_count(pts, p, q)
                    assert N * N <= n * E
                    total += N
                    checks += 1
            # ordered solutions: both orientations of each triple, plus the n trivial a=b=c
            T_q = sum(1 for a, c in pairs for b in pts
                      if a < b < c and (c - a) // gcd(b - a, c - a) == q)
            assert total == 2 * T_q + totient(q) * n
            assert (2 * T_q) ** 2 <= totient(q) ** 2 * n * E
        for K in (2, 3, 5, 8):
            low = sum(multiples_density({q for q in denominators(pts, a, c) if q <= K})
                      for a, c in pairs)
            # sum over q<=K of (1/q) #{triples of denominator q} <= K sqrt(nE)
            assert low ** 2 <= K * K * n * E
            for Q0 in (K, 2 * K, 5 * K):
                W = sieve_total(pts)
                mid = sum(F(sum(1 for b in pts if a < b < c and (c - a) // gcd(b - a, c - a) == q), q)
                          for a, c in pairs for q in range(2, Q0 + 1))
                tail = sum(F(1, q) for a, c in pairs for q in range(Q0 + 1, c - a + 1)
                           if (c - a) % q == 0 and q in denominators(pts, a, c))
                divisor_tail = sum(F(1, q) for a, c in pairs for q in range(Q0 + 1, c - a + 1)
                                   if (c - a) % q == 0)
                tau = max(sum(1 for q in range(1, d + 1) if d % q == 0)
                          for d in {c - a for a, c in pairs})
                assert W <= mid + tail <= mid + divisor_tail
                assert divisor_tail <= F(comb(n, 2) * tau, Q0 + 1)
                assert (2 * mid) ** 2 <= (Q0 - 1) ** 2 * n * E
                checks += 1
    print(f"{checks} ratio-count and split checks: N_pq^2 <= nE, W <= mid + tail with mid <= ((Q0-1)/2) sqrt(nE) <= (Q0/2) sqrt(nE).")


def expected_w(d, sigma):
    """E[w_ac | a, c in A, c-a=d] for independent sigma-random points: 1 - E_u (1-sigma)^(gcd(u,d)-1)."""
    return 1 - sum((1 - sigma) ** (gcd(u, d) - 1) for u in range(d)) / d


def check_random_sparse():
    """Random subsets of [0,M) at density sigma: exact E[W]/E[C(n,2)] and the bound sigma(2+log 1/sigma)."""
    from math import log
    # exhaustive check of the closed form on all subsets of a short interval (exact weights)
    M, sigma = 9, F(1, 3)
    exact = F(0)
    for mask in range(1 << M):
        pts = tuple(x for x in range(M) if mask >> x & 1)
        weight = sigma ** len(pts) * (1 - sigma) ** (M - len(pts))
        exact += weight * sieve_total(pts)
    assert exact == sum(((M - d) * sigma**2 * expected_w(d, sigma) for d in range(1, M)), F(0))
    rng = Random(3)
    for M, sigma in ((120, F(1, 3)), (240, F(1, 6)), (480, F(1, 12)), (960, F(1, 24))):
        EW = sum(((M - d) * sigma**2 * expected_w(d, sigma) for d in range(1, M)), F(0))
        Epairs = comb(M, 2) * sigma**2
        ratio = EW / Epairs
        s = float(sigma)
        bound = s * (2 + log(1 / s)) * M / (M - 1)
        assert float(ratio) <= bound
        line = f"random [0,{M}) at sigma={sigma}: E[W]/E[C(n,2)] = {float(ratio):.4f} <= {bound:.4f}"
        if M <= 240:
            trials, acc, npairs = 10, F(0), 0
            for _ in range(trials):
                pts = tuple(x for x in range(M) if rng.random() < sigma)
                acc += sieve_total(pts)
                npairs += comb(len(pts), 2)
            assert abs(float(acc / npairs) - float(ratio)) < 0.03
            line += f" (10 samples: {float(acc / npairs):.4f})"
        print(line)
    print("Exhaustive check of the closed form E[w|d] = 1 - E_u (1-sigma)^(gcd(u,d)-1) on [0,9).")


def marked_weight(qs, d):
    """Fraction of u mod d divisible by some q in qs (each q divides d); fast form of sieve_weight."""
    mark = bytearray(d)
    for q in set(qs):
        mark[0::q] = b"\x01" * len(range(0, d, q))
    return F(sum(mark), d)


def tail_weights(points, ks):
    """W and, for each K in ks, the weight of the denominators above K: sum_{a<c} w(Q_ac cap (K, oo))."""
    pts = sorted(points)
    totals = [F(0)] * (len(ks) + 1)
    for a, c in combinations(pts, 2):
        qs = denominators(pts, a, c)
        totals[0] += marked_weight(qs, c - a)
        for i, k in enumerate(ks):
            totals[i + 1] += marked_weight([q for q in qs if q > k], c - a)
    return totals


def scaffolded_digit_level(r):
    """A_r = B_r + G_r of lower-middle-energy section 6: B_r a most frequent level of the squared
    digit sum among r-digit base-16 numbers with digits 0..7 (smallest such level), H = 4^r and
    G_r = [0, H] + H [0, H]."""
    levels = {}
    for digits in range(8**r):
        ds = [digits >> (3 * i) & 7 for i in range(r)]
        x = sum(dig * 16**i for i, dig in enumerate(ds))
        levels.setdefault(sum(dig * dig for dig in ds), []).append(x)
    top = max(len(v) for v in levels.values())
    B = levels[min(k for k, v in levels.items() if len(v) == top)]
    H = 4**r
    G = set(range(H + 1)) | {H * i for i in range(H + 1)}
    return tuple(sorted(B)), tuple(sorted(set(B) | G)), H


def check_affine_models():
    """Proposition 4: x -> c + s x keeps every Q_ac, hence W and each tail, and the energy."""
    B, A, H = scaffolded_digit_level(2)
    assert three_aps(B) == 0 and max(A) <= H * H
    rng = Random(11)
    inputs = [A] + [tuple(sorted(rng.sample(range(60), rng.randint(3, 12)))) for _ in range(20)]
    ks = (1, 2, 3, 5, 8)
    checks = 0
    for pts in inputs:
        base = tail_weights(pts, ks)
        assert base[0] == sieve_total(pts)
        E = energy(pts)
        for c, s in ((0, -1), (3, 2), (-5, -6), (1, 12), (0, -60), (7, 720)):
            image = tuple(sorted(c + s * x for x in pts))
            for a, b in combinations(pts, 2):
                lo, hi = sorted((c + s * a, c + s * b))
                assert denominators(image, lo, hi) == denominators(pts, a, b)
            if pts is not A or abs(s) <= 60:
                assert tail_weights(image, ks) == base
                checks += 1
            assert energy(image) == E
    print(f"Affine models: Q_ac and E unchanged by x -> c + s x for s = -1, 2, -6, 12, -60, 720 "
          f"on 21 inputs; W and its tails above K = {ks} unchanged in {checks} cases. "
          f"A_2 = B_2 + G_2 has |B_2| = {len(B)} (AP-free) and N = {len(A)}.")


if __name__ == "__main__":
    accepted = run_path(str(EXPERIMENTS / "beyond2" / "triples.py"))
    check_identity_and_sieve(accepted)
    check_windings()
    check_intervals()
    check_midpoints_and_ap_free()
    check_energy_estimate()
    check_random_sparse()
    check_affine_models()
