"""Exact tests of the steps of NOTES.md §§2-4 on concrete instances.

These are sanity tests on small hosts, not proofs, and they do not import
check.py.  Everything is integer or Fraction arithmetic.

Part A (§2, incidence lemma).  For a Sidon seed S, outsiders B0, an arbitrary
graph G on S ∪ B0 in which S is independent, and a threshold H0, the script
carries out the proof literally: it lists the heavy isometries, sets aside
the outsiders lying in two listed images, discards incidences in the order of
the proof, and asserts
  * every category of discarded incidences / bad comparisons is within the
    bound used in the displayed sum (e, sqrt(2 b)|S|, 24 Q4 + 6 e, 2 b,
    b sqrt(|S| + b), 24 Q4, 6 e, 4 H0 e) and the set-aside count is at most
    (number of listed maps)^2;
  * the surviving distances avoid D, have multiplicity at most two, and the
    partner of a repeated (x, a) is (g_x(a), g_x(x)) for the unique listed
    g_x with g_x(x) in S; partners of distinct incidences at x are distinct.
The lemma's proof uses nothing about G beyond these counts, so any graph
with S independent is a legitimate test.

Part B (§3, charging).  On the same instances, with the real kernel W
(q = 24, H = 7, beta = 8/25), c = 13/1000 and the real endpoint profile:
  * sum over B x S of z  <=  (#discarded) W(0) + Q + c b (b - sum psi)
        + sum_x sum_{a in S} v(x, a) psi(g_x(a)),
  * 2Q/(tau^2 M) <= R - E_W(nu) + |S| W(0)/(tau^2 M).

Part C (§4, rounding and the quadratic bound).
  * common rounding: the two rounded indices differ by floor or ceiling of
    the scaled difference, with the interpolation weights, so the mean of an
    affine-per-cell function is exact and the mean of z is at most z;
  * the envelope: psi-piece(y) <= e_r and v(y - t) <= V_ij for every offset;
  * u'Gu + 2(Z - s h)'u >= 2 mass l - a'Ga - 2 s h'a - s^2 |h|^2/(beta q)
    for random u >= 0, a, h on a small grid, and G - beta q Id is PSD there
    (exact LDL^T).

    python3 -B experiments/erdos530/upper-new-cover/verify_identities.py
"""

import random
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations
from math import isqrt

Q_MESH, H_WIDTH, BETA, C_CAP, S_COEF = 24, 7, Fr(8, 25), Fr(13, 1000), Fr(9749, 1000)
HEIGHTS = (1000, 825, 665, 515, 390, 275, 175, 85, 5, 0)


def W(y):
    """Kernel of §4: tent of width H, area 1-beta, plus tent of width 1/q, area beta."""
    y = abs(Fr(y))
    broad = (1 - BETA) / H_WIDTH * max(Fr(0), 1 - y / H_WIDTH)
    narrow = BETA * Q_MESH * max(Fr(0), 1 - y * Q_MESH)
    return broad + narrow


def v_of(y):
    return min(W(y) / 2, C_CAP)


def z_of(y):
    return W(y) / 2 + v_of(y)


def left_profile(y):
    """Left endpoint profile on the real line, zero for y < 0 and y >= 9/2."""
    y = Fr(y)
    if y < 0 or y >= Fr(9, 2):
        return Fr(0)
    j = int(2 * y)
    f = 2 * y - j
    return Fr(HEIGHTS[j] * (1 - f) + HEIGHTS[j + 1] * f, 1000)


def psi(y, R):
    y = Fr(y)
    if y < 0 or y > R:
        return Fr(0)
    return left_profile(y) + left_profile(R - y)


def random_sidon(rng, M, size):
    S, sums = [], set()
    for a in rng.sample(range(1, M + 1), M):
        new = {a + c for c in S} | {2 * a}
        if not new & sums:
            S.append(a)
            sums |= new
        if len(S) == size:
            break
    return sorted(S)


def additive_quadruples(points):
    """All 4-sets with an equal sum of two disjoint pairs."""
    by_sum = defaultdict(list)
    for p, r in combinations(sorted(points), 2):
        by_sum[p + r].append((p, r))
    quads = set()
    for pairs in by_sum.values():
        for (p, r), (p2, r2) in combinations(pairs, 2):
            if len({p, r, p2, r2}) == 4:
                quads.add(frozenset((p, r, p2, r2)))
    return quads


def instance(rng):
    M = rng.choice([400, 900, 2500, 6000])
    S = random_sidon(rng, M, rng.randrange(6, max(7, isqrt(M) // 2)))
    Sset = set(S)
    # Outsiders: translates and reflections of S (to force repeated distances),
    # midpoint-type points 2a - u, and random points.
    pool = set()
    origin = {}                 # outsider -> the seed point it was moved from
    for _ in range(rng.randrange(1, 4)):
        t = rng.randrange(-M // 3, M // 3)
        pool |= {a + t for a in S}
        origin.update({a + t: a for a in S})
    for _ in range(rng.randrange(1, 4)):
        t = rng.randrange(2, 2 * M)
        pool |= {t - a for a in S}
        origin.update({t - a: a for a in S})
    pool |= {2 * a - u for a in S for u in S if rng.random() < 0.1}
    pool |= {rng.randrange(1, M + 1) for _ in range(isqrt(M))}
    pool = sorted(x for x in pool if 1 <= x <= M and x not in Sset)
    B0 = rng.sample(pool, min(len(pool), rng.randrange(4, 3 * len(S))))
    U = Sset | set(B0)
    quads = additive_quadruples(U)
    # Graph: S independent.  Put an edge in a random share of the quadruples.
    edges = set()
    share = rng.choice([0.0, 0.5, 0.9, 1.0])
    for quad in quads:
        if rng.random() < share:
            outs = [p for p in quad if p not in Sset]
            if not outs:
                continue
            x = rng.choice(outs)
            other = rng.choice([p for p in quad if p != x])
            edges.add(frozenset((x, other)))
    if rng.random() < 0.5:
        # Structured mode: join each moved copy to its source.  Then two copies
        # x = g(a2), y = g(a) under the same map give a repeated distance whose
        # quadruple has the edge x a2, which is how doubles survive in §2.
        edges |= {frozenset((x, origin[x])) for x in B0 if x in origin}
    for _ in range(rng.randrange(0, 6)):       # a few arbitrary extra edges
        x = rng.choice(B0)
        y = rng.choice(sorted(U - {x}))
        edges.add(frozenset((x, y)))
    H0 = rng.choice([2, 3, 4, 6])
    return M, S, B0, edges, quads, H0


def run_instance(rng, stats):
    M, S, B0, edges, quads, H0 = instance(rng)
    Sset = set(S)
    D = {a - c for a in S for c in S if a > c}
    assert len(D) == len(S) * (len(S) - 1) // 2
    assert not any(e <= Sset for e in edges)                    # S independent

    # --- the list of heavy isometries, as (sign, t): z -> sign*z + t ---------
    r_sum = Counter(x + a for x in B0 for a in S)
    r_dif = Counter(x - a for x in B0 for a in S)
    b0 = len(B0)
    for r in (r_sum, r_dif):
        assert sum(c * c for c in r.values()) <= b0 * len(S) + b0 * (b0 - 1)
    listed = {(-1, t) for t, c in r_sum.items() if c >= H0}
    listed |= {(1, sg * t) for t, c in r_dif.items() if c >= H0 for sg in (1, -1)}
    bound_sq = b0 * len(S) + b0 * (b0 - 1)
    assert len(listed) * H0 * H0 <= 3 * bound_sq                # J m^2 / H0^2
    inverse = {(-1, t): (-1, t) for sg, t in listed if sg == -1}
    inverse.update({(1, t): (1, -t) for sg, t in listed if sg == 1})
    assert all(inverse[g] in listed for g in listed)
    images = {g: {g[0] * a + g[1] for a in S} for g in listed}
    for g, g2 in combinations(sorted(listed), 2):
        assert len(images[g] & images[g2]) <= 2
    in_images = Counter(x for g in listed for x in images[g] if x in set(B0))
    aside = {x for x, c in in_images.items() if c >= 2}
    assert len(aside) <= len(listed) ** 2
    B = [x for x in B0 if x not in aside]
    if rng.random() < 0.5 and len(B) > 3:                       # any subset B
        B = rng.sample(B, rng.randrange(2, len(B) + 1))
    b = len(B)
    Bset = set(B)
    g_into = {}
    for x in B:
        maps = [g for g in listed if g[0] * x + g[1] in Sset]
        assert len(maps) <= 1
        if maps:
            g_into[x] = maps[0]

    U = Sset | Bset
    e = sum(1 for ed in edges if ed <= U)
    edge = {ed for ed in edges if ed <= U}
    q4 = sum(1 for quad in quads if quad <= U
             and not any(frozenset(p) in edge for p in combinations(quad, 2)))

    # --- phase 1 ---------------------------------------------------------------
    pair_of = {a - c: (a, c) for a in S for c in S if a > c}
    kept, n_edge, n_mid, n_quad = [], 0, 0, 0
    for x in B:
        for a in S:
            if frozenset((x, a)) in edge:
                n_edge += 1
            elif abs(x - a) in D:
                if a in pair_of[abs(x - a)]:
                    n_mid += 1
                else:
                    n_quad += 1
            else:
                kept.append((x, a))
    assert n_edge <= e
    assert n_mid * n_mid <= 2 * len(S) ** 2 * b                 # Cauchy-Schwarz
    assert n_quad <= 24 * q4 + 6 * e

    # --- phase 2: bad ordered comparisons -------------------------------------
    by_d = defaultdict(list)
    for x, a in kept:
        by_d[abs(x - a)].append((x, a))
    bad = set()
    cnt = Counter()
    for d, incs in by_d.items():
        for (x, a) in incs:
            for (y, a2) in incs:
                if (x, a) == (y, a2):
                    continue
                if x == y:
                    kind = "same_x"
                elif a == a2:
                    kind = "same_a"
                else:
                    quad = frozenset((x, y, a, a2))
                    assert len(quad) == 4 and quad in quads
                    has = {frozenset(p) for p in combinations(quad, 2)} & edge
                    # the isometry with g(x) = a2 and g(a) = y
                    if x - a == a2 - y:
                        g = (1, a2 - x)
                    else:
                        assert x - a == y - a2
                        g = (-1, x + a2)
                    assert g[0] * x + g[1] == a2 and g[0] * a + g[1] == y
                    if not has:
                        kind = "edge_free"
                    elif frozenset((x, y)) in has:
                        kind = "edge_xy"
                    else:
                        assert has <= {frozenset((x, a2)), frozenset((y, a))}
                        kind = "unlisted" if g not in listed else None
                if kind:
                    cnt[kind] += 1
                    bad.add((x, a))
    assert cnt["same_x"] <= 2 * b
    assert cnt["same_a"] ** 2 <= b * b * (len(S) + b)
    assert cnt["edge_free"] <= 24 * q4
    assert cnt["edge_xy"] <= 6 * e
    assert cnt["unlisted"] <= 4 * H0 * e
    survivors = [inc for inc in kept if inc not in bad]
    discarded = b * len(S) - len(survivors)
    assert discarded <= (e + n_mid + 24 * q4 + 6 * e) + sum(cnt.values())

    # --- conclusions -----------------------------------------------------------
    by_d = defaultdict(list)
    for x, a in survivors:
        by_d[abs(x - a)].append((x, a))
    partners = defaultdict(list)
    doubles = 0
    for d, incs in by_d.items():
        assert d not in D and len(incs) <= 2
        if len(incs) == 2:
            doubles += 1
            stats["doubles_translation" if g_into[incs[0][0]][0] == 1
                  else "doubles_reflection"] += 1
            for (x, a), (y, a2) in (incs, incs[::-1]):
                sg, t = g_into[x]
                assert (sg * a + t, sg * x + t) == (y, a2)
                partners[x].append(y)
    for x, ys in partners.items():
        assert len(set(ys)) == len(ys) and x not in ys and set(ys) <= Bset
    stats["instances"] += 1
    stats["doubles"] += doubles
    stats["listed"] += len(listed)
    stats["aside"] += len(aside)
    stats["discarded"] += discarded
    stats["survivors"] += len(survivors)

    # --- Part B: the charging inequality of §3 ---------------------------------
    R = rng.choice([32, 100, 135])
    tau = Fr(1, R)

    def u(zc):
        return Fr(R * (2 * zc - 1), 2 * M)

    def sc(d):
        return Fr(R * d, M)

    total = sum(z_of(sc(abs(x - a))) for x in B for a in S)
    Qsum = sum(W(sc(d)) for d in range(1, M + 1) if d not in D)
    psi_sum = sum(psi(u(y), R) for y in B)
    second = Fr(0)
    for x in B:
        if x in g_into:
            sg, t = g_into[x]
            second += sum(v_of(sc(abs(x - a))) * psi(u(sg * a + t), R) for a in S)
    rhs = discarded * W(0) + Qsum + C_CAP * b * (b - psi_sum) + second
    assert total <= rhs, (total, rhs)
    # the distance budget against the energy
    energy = sum(W(u(a) - u(a2)) for a in S for a2 in S) / (tau * tau * M)
    assert 2 * Qsum / (tau * tau * M) <= R - energy + len(S) * W(0) / (tau * tau * M)
    stats["slack_B"] = min(stats.get("slack_B", 10**9), float(rhs - total))


def part_c(rng):
    q = Q_MESH
    # tent integral and grid diagonal
    assert (1 - BETA) + BETA == 1 and W(Fr(1, q)) == (1 - BETA) / H_WIDTH * (1 - Fr(1, q * H_WIDTH))
    assert all(W(Fr(j, q)) - (1 - BETA) / H_WIDTH * max(Fr(0), 1 - Fr(j, q * H_WIDTH))
               == (BETA * q if j == 0 else 0) for j in range(0, 400))
    env = [left_profile(Fr(max(0, r - 2), q)) for r in range(0, 9 * q // 2 + 4)]
    assert env[-1] == 0 and env[0] == env[2] == 1
    denom = 240                       # offsets V = k/denom + tiny, coordinates on 1/720
    for _ in range(1500):
        t = Fr(rng.randrange(0, 40 * 720), 720)
        y = Fr(rng.randrange(0, 40 * 720), 720)
        vals_z, vals_w, lo_hi = [], [], set()
        for k in range(denom):
            V = Fr(2 * k + 1, 2 * denom)
            i, j = int(q * t + V), int(q * y + V)
            lo_hi.add(j - i)
            vals_w.append(W(Fr(j - i, q)))
            vals_z.append(z_of(Fr(j - i, q)))
            # ordinate bound for v
            assert v_of(y - t) <= min(C_CAP, W(Fr(max(0, abs(j - i) - 1), q)) / 2)
            # envelope bound for a rightward and a leftward piece with peak at t
            if y >= t:
                r = j - int(q * t)                       # floor(q a)
                assert r >= 0 and left_profile(y - t) <= (env[r] if r < len(env) else 0)
            if y <= t:
                r = -((-q * t) // 1) - j                 # ceil(q a) - j
                assert r >= 0 and left_profile(t - y) <= (env[int(r)] if r < len(env) else 0)
        sd = q * (y - t)
        assert lo_hi <= {sd.__floor__(), sd.__ceil__()}
        # the 240 offsets are equidistributed mod 1 relative to coordinates on 1/720
        assert sum(vals_w) / denom == W(y - t)
        assert sum(vals_z) / denom <= z_of(y - t)
    # psi(t) under rounding
    for R in (32, 100):
        for _ in range(300):
            t = Fr(rng.randrange(0, R * 720 + 1), 720)
            vals = [psi(Fr(int(q * t + Fr(2 * k + 1, 2 * denom)), q), R) for k in range(denom)]
            assert sum(vals) / denom == psi(t, R)

    # quadratic lower bound and PSD on a small grid
    n = 60
    G = [[W(Fr(j - k, q)) for k in range(n)] for j in range(n)]
    A = [[G[j][k] - (BETA * q if j == k else 0) for k in range(n)] for j in range(n)]
    for j in range(n):                                   # exact LDL^T, pivots >= 0
        piv = A[j][j]
        assert piv >= 0
        if piv == 0:
            assert all(A[k][j] == 0 for k in range(j, n))
            continue
        for k in range(j + 1, n):
            f = A[k][j] / piv
            if f:
                for l in range(j, n):
                    A[k][l] -= f * A[j][l]
    worst = None
    for _ in range(300):
        i = rng.randrange(n)
        a = [Fr(rng.randrange(-20, 60), 16) for _ in range(n)]
        uvec = [Fr(rng.randrange(0, 40), 8) if rng.random() < 0.6 else Fr(0) for _ in range(n)]
        h = [Fr(rng.randrange(0, 13), 1000) for _ in range(n)]
        Z = [S_COEF * z_of(Fr(j - i, q)) for j in range(n)]
        Ga = [sum(G[j][k] * a[k] for k in range(n)) for j in range(n)]
        level = min(Z[j] + Ga[j] for j in range(n))
        if level <= 0:
            continue
        lhs = (sum(uvec[j] * G[j][k] * uvec[k] for j in range(n) for k in range(n))
               + 2 * sum((Z[j] - S_COEF * h[j]) * uvec[j] for j in range(n)))
        rhs = (2 * sum(uvec) * level - sum(a[j] * Ga[j] for j in range(n))
               - 2 * S_COEF * sum(h[j] * a[j] for j in range(n))
               - S_COEF ** 2 * sum(x * x for x in h) / (BETA * q))
        assert lhs >= rhs
        worst = lhs - rhs if worst is None else min(worst, lhs - rhs)
    return worst


def main():
    rng = random.Random(530)
    stats = Counter()
    for _ in range(300):
        run_instance(rng, stats)
    slack = stats.pop("slack_B")
    print("Part A/B: %d instances; listed maps %d, set aside %d, discarded %d, "
          "surviving incidences %d, repeated distances %d (%d by a translation, %d by a "
          "reflection); all category bounds and the partner description hold; least slack "
          "in the charging inequality %.4f"
          % (stats["instances"], stats["listed"], stats["aside"], stats["discarded"],
             stats["survivors"], stats["doubles"], stats["doubles_translation"],
             stats["doubles_reflection"], slack))
    worst = part_c(rng)
    print("Part C: common rounding, ordinate and envelope bounds, psi(t), G - beta q Id PSD "
          "(60 nodes), quadratic bound (least slack %.4f): passed" % float(worst))


if __name__ == "__main__":
    main()
