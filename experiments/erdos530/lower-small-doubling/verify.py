"""Independent recomputation for VERIFY.md (task t-38224e7793).

Shares no code with check.py (which I had read): the occupancy integrals use a
different exact method (all 2m half-windows at once, see `torus_integral`), the
graph, energy, short-model and digit checks are written from NOTES.md.
Only section 9 imports the note's own quadrature, to compare the two values.

Run from the repository root:
    python3 -B experiments/erdos530/lower-small-doubling/verify.py
"""

from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import ceil, floor, gcd
from pathlib import Path
from random import Random
from runpy import run_path


# ---------------------------------------------------------------- section 1
def torus_integral(points, m, stats):
    """Exact integral over (theta, f) in [0,1)^2 of stats(c), where
    c[x] = floor(2m*x*theta + f) mod 2m is the index of the width-1/(2m) cell
    holding z_x.  The integer part K of psi = 2m*phi only rotates the cells, so
    averaging a statistic of the retained (even) cells over K gives one half of
    the same statistic over all 2m cells.  On a theta-cell that avoids
    2m*x*theta in Z and 2m*(x-y)*theta in Z the breakpoints in f are linear in
    theta and their order is fixed, so the midpoint rule in theta is exact."""
    big = 2 * m
    points = sorted(points)
    moduli = {abs(x) for x in points if x} | {b - a for a, b in combinations(points, 2)}
    cuts = sorted({Q(0), Q(1)} | {Q(k, big * d) for d in moduli for k in range(big * d + 1)})
    totals = [Q(0)] * len(stats)
    for lo, hi in zip(cuts, cuts[1:]):
        theta = (lo + hi) / 2
        base, jump = [], []
        for x in points:
            y = big * x * theta
            base.append(floor(y))
            jump.append(1 - (y - floor(y)))          # c_x increases by one at f = jump
        marks = sorted({Q(0), Q(1)} | {t for t in jump if t < 1})
        for a, b in zip(marks, marks[1:]):
            f = (a + b) / 2
            cells = tuple((i + (f >= t)) % big for i, t in zip(base, jump))
            for k, stat in enumerate(stats):
                totals[k] += (hi - lo) * (b - a) * stat(cells)
    return totals


def occupied_mean(points, m):
    """E H for the retained labels: half the mean number of occupied cells."""
    return torus_integral(points, m, [lambda c: len(set(c))])[0] / 2


def progressions(points):
    pts = set(points)
    return sum((a + c) % 2 == 0 and (a + c) // 2 in pts for a, c in combinations(sorted(pts), 2))


def section1():
    # pair and progression collision probabilities
    for m in (1, 2, 3, 5, 7):
        for x, y in ((0, 1), (0, 3), (-2, 5), (4, 10)):
            pair = torus_integral((x, y), m, [lambda c: c[0] == c[1]])[0] / 2
            assert pair == Q(1, 4 * m), (m, x, y, pair)
        for x, d in ((0, 1), (0, 2), (-3, 5), (1, 7)):
            triple = torus_integral((x, x + d, x + 2 * d), m,
                                    [lambda c: c[0] == c[1] == c[2]])[0] / 2
            assert triple == Q(1, 8 * m), (m, x, d, triple)
        # a non-progression triple is NOT 1/(8m) in general: the charge is specific
        other = torus_integral((0, 1, 3), m, [lambda c: c[0] == c[1] == c[2]])[0] / 2
        assert other != Q(1, 8 * m) or m == 1
    # inequality (1) before the factor b/m, on all nonempty subsets of 8 sites
    cases = equal = 0
    values = {}
    for mask in range(1, 2 ** 8):
        pts = [i - 3 for i in range(8) if mask >> i & 1]
        n, p = len(pts), progressions(pts)
        for m in (1, 2, 3, 5):
            mean = occupied_mean(pts, m)
            lower = Q(n, 2) - Q(n * (n - 1) - p, 8 * m)
            assert mean >= lower, (pts, m, mean, lower)
            # equality iff every nonconsecutive pair of every fibre is charged:
            # certainly when n <= 2, or n == 3 and the set is a progression
            if n <= 2 or (n == 3 and p == 1):
                assert mean == lower
            equal += mean == lower
            values[mask, m] = mean
            cases += 1
    # fibre identity 1 = k - C(k,2) + C(k-1,2) for k >= 1 (and it fails at k = 0)
    for k in range(1, 40):
        assert 1 == k - k * (k - 1) // 2 + (k - 1) * (k - 2) // 2
    print(f"[1] pair collision 1/(4m), progression collision 1/(8m): exact for m=1,2,3,5,7")
    print(f"[1] inequality (1): {cases} exact occupancy means, equality in {equal}")
    return values


# ---------------------------------------------------------------- section 1b
def ruzsa_set(q):
    """Graph of i -> g^i in Z/(q-1) x Z/q, pushed to Z/(q(q-1)) by CRT."""
    order = lambda g: next(k for k in range(1, q) if pow(g, k, q) == 1)
    g = next(g for g in range(2, q) if order(g) == q - 1) if q > 2 else 1
    m = q * (q - 1)
    out = {next(x for x in range(m) if x % (q - 1) == i and x % q == pow(g, i, q))
           for i in range(q - 1)}
    return out, m


def is_sidon(points, modulus=None):
    seen = set()
    for a, b in combinations(sorted(points), 2):
        for s in ((a + b),):
            s = s % modulus if modulus else s
            if s in seen:
                return False
            seen.add(s)
    for a in points:
        s = 2 * a % modulus if modulus else 2 * a
        if s in seen:
            return False
        seen.add(s)
    return True


def section2_asymptotics():
    for q in (3, 5, 7, 11, 13, 17):
        template, m = ruzsa_set(q)
        assert len(template) == q - 1 and is_sidon(template, m)
    # squared coefficient at c = 3(1-rho)/4 and at c = 3/4
    for rho in (Q(0), Q(83, 160083), Q(1, 100), Q(1, 4), Q(1, 2)):
        coef_sq = lambda c: (Q(1, 2) - (1 - rho) / (8 * c)) ** 2 / c
        best = 3 * (1 - rho) / 4
        assert coef_sq(best) == 4 / (27 * (1 - rho))
        for k in range(1, 400):                       # maximum on a grid of c
            c = Q(k, 200)
            if Q(1, 2) - (1 - rho) / (8 * c) > 0:
                assert coef_sq(c) <= coef_sq(best)
        # at c = 3/4 the coefficient is (2/sqrt3)(1/3 + rho/6) = c0 + rho/(3 sqrt3)
        assert coef_sq(Q(3, 4)) == Q(4, 3) * (Q(1, 3) + rho / 6) ** 2
    assert 4 / (27 * (1 - Q(83, 160083))) == Q(77, 200) ** 2
    assert Q(1, 27) > Q(1, 36)                        # 1/(3 sqrt3) > 1/6
    print("[1] Ruzsa sets Sidon for q<=17; optimum c=3(1-rho)/4, value 4/(27(1-rho)); "
          "threshold 83/160083")


# ---------------------------------------------------------------- section 2
def removal_parameters(eps):
    """Mathlib: triangleRemovalBound eps = min (2*ceil(4/eps)^3)^-1
    ((1 - min 1 eps/4) * (eps / (16 * bound (eps/8) ceil(4/eps)))^3),
    bound t l = S * 16^S, S = stepBound^[floor(4/t^5)] (initialBound t l),
    initialBound t l = max 7 (max l (floor(log(100/t^5)/log 4) + 1))."""
    t = eps / 8
    parts = ceil(4 / eps)
    arg = 100 / t ** 5
    log4 = 0
    while 4 ** (log4 + 1) <= arg:
        log4 += 1
    return parts, max(7, parts, log4 + 1), floor(4 / t ** 5)


def section2_constants():
    rows = []
    for k in (Q(2), Q(9, 4), Q(5, 2), Q(4), Q(10)):
        c = ceil(1 + k + k * k)
        eps = Q(1, c * c)
        parts, start, iterations = removal_parameters(eps)
        prefactor = (1 - eps / 4) * (eps / 16) ** 3          # T = prefactor / B^3, B >= 1
        assert parts == 4 * c * c and parts <= 5 / eps
        assert prefactor < Q(1, 2 * parts ** 3)               # the min is the displayed term
        rho = c ** 3 * prefactor / 2                          # rho_K * B^3
        assert 0 < rho < 1 and c ** 3 * Q(1, 2 * parts ** 3) / 2 < 1
        kappa = c ** 3 * prefactor / 12
        assert kappa == (1 - eps / 4) / (49152 * c ** 3)
        rows.append((k, c, start, iterations, kappa))
        print(f"[2] K={k}: C={c}, eps=1/{c * c}, u_0={start}, j={iterations}, "
              f"kappa_K=({kappa})/B_*^3")
    assert rows[3][3] == 2186265359574761472
    for eta in (Q(1), Q(1, 2), Q(1, 10)):                     # Theorem 3 parameters
        c, gamma = ceil(1 + 8 / eta), (eta / 4) ** 2
        assert 0 < gamma / c ** 2 <= 1
    return rows


def lemma2_graph(points, pairs):
    """Tripartite graph of Lemma 2 on tagged vertices; returns its triangle count
    after checking edge-disjointness and the upper bound N(N+2P)."""
    pts = set(points)
    xa, az, xz = set(), set(), set()
    for a, b in pairs:
        e1, e2, e3 = (b - a, b), (b, b + a), (b - a, b + a)
        assert e1 not in xa and e2 not in az and e3 not in xz      # edge-disjoint
        xa.add(e1), az.add(e2), xz.add(e3)
    triangles = 0
    solutions = set()
    for (x, b) in xa:
        for (b2, z) in az:
            if b2 == b and (x, z) in xz:
                p, r = b - x, z - b
                assert p in pts and r in pts and (z - x) % 2 == 0 and (z - x) // 2 in pts
                solutions.add((b, p, r))
                triangles += 1
    n = len(pts)
    assert len(solutions) == triangles                              # (b,p,r) determines it
    assert len(pairs) <= triangles <= n * (n + 2 * progressions(pts))
    return triangles


def section2_graphs():
    rng = Random(530)
    graphs = strict = 0
    for trial in range(300):
        n = rng.randint(2, 11)
        pts = rng.sample(range(-15, 16) if trial % 2 else range(0, 14), n)
        diffs = sorted({b - a for a in pts for b in pts})
        sums = sorted({b + a for a in pts for b in pts})
        if trial % 3 == 0:
            xs, zs = set(diffs), set(sums)
        else:
            xs = set(rng.sample(diffs, rng.randint(1, len(diffs))))
            zs = set(rng.sample(sums, rng.randint(1, len(sums))))
        pairs = [(a, b) for a in pts for b in pts if b - a in xs and b + a in zs]
        triangles = lemma2_graph(pts, pairs)
        strict += triangles > len(pairs)
        graphs += 1
        if trial % 3 == 0:                                          # |A-A| N <= |A+A|^2
            assert len(diffs) * n <= len(sums) ** 2
    print(f"[2] Lemma 2 graph: {graphs} random instances, designated triangles edge-disjoint, "
          f"all triangles <= N(N+2P); {strict} have unintended triangles")


# ---------------------------------------------------------------- section 3
def section3():
    rng = Random(3)
    families = [list(range(n)) for n in (5, 9, 16)]
    families += [[x * x for x in range(1, 10)], [2 ** i for i in range(9)]]
    families += [sorted(rng.sample(range(60), rng.randint(4, 14))) for _ in range(60)]
    families.append(sorted(set(range(22)) | {977 * i * i + 31 for i in range(1, 8)}))
    proper = 0
    for pts in families:
        n = len(pts)
        rs, rd = {}, {}
        for a in pts:
            for b in pts:
                rs[a + b] = rs.get(a + b, 0) + 1
                rd[a - b] = rd.get(a - b, 0) + 1
        energy = sum(v * v for v in rs.values())
        assert energy == sum(v * v for v in rd.values())
        assert energy * len(rs) >= n ** 4                           # Cauchy-Schwarz
        assert (n + 2 * progressions(pts)) ** 2 <= n * energy
        eta = Q(energy, n ** 3)
        alpha = eta / 4
        pop_s = {s for s, v in rs.items() if v >= alpha * n}
        pop_d = {d for d, v in rd.items() if v >= alpha * n}
        assert len(pop_s) <= n / alpha and len(pop_d) <= n / alpha
        ptset = set(pts)
        by_f, lost = {}, 0
        for a, b, c in product(pts, repeat=3):
            d = a + b - c
            if d not in ptset:
                continue
            if a + b in pop_s and a - c in pop_d and a - d in pop_d:
                by_f.setdefault(a - d, set()).add((a, b))
            else:
                lost += 1
        assert lost <= 3 * alpha * n ** 3
        assert sum(len(v) for v in by_f.values()) >= alpha * n ** 3
        f, kept = max(by_f.items(), key=lambda kv: len(kv[1]))
        assert len(kept) >= alpha ** 2 * n ** 2
        xs = {-e - f for e in pop_d}
        assert all(b - a in xs and b + a in pop_s for a, b in kept)
        pairs = [(a, b) for a in pts for b in pts if b - a in xs and b + a in pop_s]
        cbound = ceil(1 + 8 / eta)
        assert len(xs) + n + len(pop_s) <= cbound * n
        assert len(pairs) >= (eta / 4) ** 2 * n * n
        lemma2_graph(pts, pairs)
        proper += len(pairs) < n * n
    print(f"[3] Theorem 3 on {len(families)} sets: popular labels, common shift f, "
          f"|X|+N+|Z| <= ceil(1+8/eta)N, gamma=(eta/4)^2; {proper} with a proper subgraph")


# ---------------------------------------------------------------- section 4
def section4():
    total = hyp = tight = 0
    for span in range(1, 19):
        inner = list(range(1, span))
        for mask in range(1 << len(inner)):
            pts = [0] + [x for i, x in enumerate(inner) if mask >> i & 1] + [span]
            if reduce(gcd, pts) != 1:
                continue
            total += 1
            n = len(pts)
            s2 = len({a + b for a in pts for b in pts})
            res = {a % span for a in pts}
            dd = {(a + b) % span for a in res for b in res}
            assert len(res) == n - 1 and len(dd) <= s2 - n         # the N losses, always
            if 2 * s2 < 5 * n - 3:
                hyp += 1
                d = n - 1
                assert 2 * len(dd) < 3 * d
                diff = {(a - b) % span for a in res for b in res}
                for h in diff:
                    assert 2 * len(res & {(a + h) % span for a in res}) > d
                assert len(diff) == span and 2 * d > span and len(dd) == span
                assert span <= s2 - n
                tight += span == s2 - n
    # extraction: every translate of the Ruzsa set gives a Sidon subset, mean N/q
    model = [x for x in range(131) if x % 9 != 2]
    image = [10 ** 9 + 7 - 144 * x for x in model]
    n, s2 = len(image), len({a + b for a in image for b in image})
    assert 2 * s2 < 5 * n - 3 and max(model) <= s2 - n
    q = next(p for p in range(2, 100) if all(p % r for r in range(2, p)) and p * (p - 1) >= s2 - n + 1)
    template, m = ruzsa_set(q)
    sizes = []
    for shift in range(m):
        keep = [10 ** 9 + 7 - 144 * x for x in model if (x + shift) % m in template]
        assert is_sidon(keep)
        sizes.append(len(keep))
    assert Q(sum(sizes), m) == Q(n, q)
    assert Q(2, 3) > Q(4, 5) ** 2
    print(f"[4] Proposition 4: {total} normalized sets with max <= 18, {hyp} in the range "
          f"2|A+A| < 5N-3, all steps hold, L = |A+A|-N in {tight}")
    print(f"[4] extraction: N={n}, |A+A|={s2}, q={q}, mean {Q(n, q)}, best {max(sizes)}")


# ---------------------------------------------------------------- section 5
def max_sidon(points):
    best = 0
    pts = sorted(points)
    for r in range(len(pts), 0, -1):
        if any(is_sidon(c) for c in combinations(pts, r)):
            return r
    return best


def section5():
    sets = 0
    for mask in range(1, 2 ** 11):
        pts = [i for i in range(11) if mask >> i & 1]
        n, p = len(pts), progressions(pts)
        f = 0
        for a, b, c, d in combinations(pts, 4):
            assert a + b != c + d and a + c != b + d               # only outer = inner
            f += a + d == b + c
        r = {}
        for a in pts:
            for b in pts:
                r[a + b] = r.get(a + b, 0) + 1
        assert sum(v * v for v in r.values()) == 2 * n * n - n + 4 * p + 8 * f
        sets += 1
    # deletion bound s(A) >= pN - p^3 P - p^4 F, with exact s(A), p in {1/4,1/2,3/4,1}
    for pts in ([0, 1, 2, 3, 4, 5, 6], [0, 1, 3, 4, 9, 10, 12, 13], [0, 2, 3, 7, 8, 11, 15]):
        n, p3 = len(pts), progressions(pts)
        f = sum(a + d == b + c for a, b, c, d in combinations(pts, 4))
        s = max_sidon(pts)
        for p in (Q(1, 4), Q(1, 2), Q(3, 4), Q(1)):
            assert s >= p * n - p ** 3 * p3 - p ** 4 * f
    assert Q(1, 2) - Q(14, 16 * 8) == Q(25, 64) > Q(77, 200)
    print(f"[5] E = 2N^2 - N + 4P + 8F on {sets} subsets of [0,10]; 1/2 - 14/128 = 25/64")
    for h in (1, 2, 3):
        side = 3 ** h
        words = [sum(d * 3 ** i for i, d in enumerate(ds)) for ds in product((0, 1), repeat=2 * h)]
        anchors = set(range(side + 1)) | {j * side for j in range(side + 1)}
        pts = sorted(set(words) | anchors)
        n = len(pts)
        assert len(anchors) == 2 * side and len(words) == 4 ** h
        rb = {}
        for a in words:
            for b in words:
                rb[a + b] = rb.get(a + b, 0) + 1
        assert sorted(rb) == list(range(side * side)) and sum(v * v for v in rb.values()) == 36 ** h
        assert progressions(words) == 0
        ra = {}
        for a in pts:
            for b in pts:
                ra[a + b] = ra.get(a + b, 0) + 1
        energy = sum(v * v for v in ra.values())
        assert 36 ** h <= energy <= 36 ** h + 4 * len(anchors) * n * n
        # rigidity: propagate psi(x) = u + v x from psi(0), psi(1) through the three relations
        known = {0, 1}
        for j in range(2, side + 1):
            assert j - 1 in known and j in anchors                  # j + 0 = (j-1) + 1
            known.add(j)
        for j in range(2, side + 1):
            assert (j - 1) * side in known and side in known        # jL + 0 = (j-1)L + L
            known.add(j * side)
        for x in pts:
            j, r = divmod(x, side)
            assert j * side in known and r in known                 # x + 0 = jL + r
            known.add(x)
        assert known == set(pts) and max(pts) - min(pts) == side * side
        # binary reading preserves pair-sum equalities on the words
        binary = {w: sum(d * 2 ** i for i, d in enumerate(ds))
                  for w, ds in zip(words, product((0, 1), repeat=2 * h))}
        assert sorted(binary.values()) == list(range(4 ** h))
        image = {}
        for a in words:
            for b in words:
                assert image.setdefault(a + b, binary[a] + binary[b]) == binary[a] + binary[b]
        print(f"[5] Example 5, h={h}: N={n}, |A+A|={len(ra)}, E(A)={energy}, "
              f"E/N^2.5={energy / n ** 2.5:.3f}, E/N^3={energy / n ** 3:.4f}")


# ---------------------------------------------------------------- section 9
def compare_with_note(values):
    here = Path(__file__).resolve().parents[1]
    theirs = run_path(str(here / "beyond2" / "triples.py"))["occupied_exact"]
    for (mask, m), mean in values.items():
        pts = {i - 3 for i in range(8) if mask >> i & 1}
        assert theirs(pts, m) == mean, (pts, m)
    print(f"[9] all {len(values)} occupancy means equal the note's quadrature values")


if __name__ == "__main__":
    occupancy = section1()
    section2_asymptotics()
    section2_constants()
    section2_graphs()
    section3()
    section4()
    section5()
    compare_with_note(occupancy)
    print("verify.py: all checks passed")
