#!/usr/bin/env python3
"""Checks for CLIQUE_COVER.md (P9ek). Standard library only.

Parts A, B, C use exact integers and Fractions. Part D is a seeded simulation, a sanity check only.
Run: python3 -IB clique_cover_check.py > clique_cover_check.log   (exit 0 iff every assertion holds)
"""
import random
from fractions import Fraction as Q
from itertools import combinations


def maximal_cliques(adj):
    out = []

    def go(r, p, x):
        if not p and not x:
            out.append(frozenset(r))
            return
        for v in sorted(p):
            go(r | {v}, p & adj[v], x & adj[v])
            p, x = p - {v}, x | {v}
    go(frozenset(), frozenset(adj), frozenset())
    return out


def independent_sets(adj):
    out = [frozenset()]
    for v in sorted(adj):
        out += [s | {v} for s in out if not s & adj[v]]
    return out


# ---- Part A: C5 with every vertex replaced by a t-clique ------------------------------------------
def part_a():
    print("A. C5[K_t] at x = 1/(2t)")
    for t in (1, 2, 3):
        V = [(i, a) for i in range(5) for a in range(t)]
        adj = {u: frozenset(v for v in V if v != u and (u[0] - v[0]) % 5 in (0, 1, 4)) for u in V}
        fam = [frozenset((j % 5, a) for j in (i, i + 1) for a in range(t)) for i in range(5)]
        cl = maximal_cliques(adj)
        assert set(cl) == set(fam) and len(cl) == 5
        assert all(any({u, v} <= K for K in fam) for u in V for v in adj[u])
        r = max(sum(v in K for K in fam) for v in V)
        s = max(len(K & L) for K, L in combinations(fam, 2))
        x = Q(1, 2 * t)
        assert r == 2 and s == t and all(len(K) * x == 1 for K in fam) and s * x == Q(1, 2)
        ind = independent_sets(adj)
        alpha = max(map(len, ind))
        need = len(V) * x / alpha
        # the same factor suffices: uniform over the independent pairs {(i,a), (i+2,b)}
        pairs = [S for S in ind if len(S) == 2]
        assert all(Q(sum(v in S for S in pairs), len(pairs)) == x / need for v in V)
        assert alpha == 2 and need == Q(5, 4)
        print(f"  t={t}: |V|={len(V)} r={r} s={s} s*delta=1/2, clique sums 1, alpha={alpha}, "
              f"least factor {need} (attained)")


# ---- Part B: line graphs ---------------------------------------------------------------------------
def simplex_max(A, c):
    """max c.y, A y <= 1, y >= 0 (exact, Bland's rule); returns y and the dual multipliers."""
    m, n = len(A), len(c)
    T = [[Q(v) for v in A[i]] + [Q(int(i == j)) for j in range(m)] + [Q(1)] for i in range(m)]
    z = [-Q(v) for v in c] + [Q(0)] * (m + 1)
    B = [n + i for i in range(m)]
    while True:
        e = next((j for j in range(n + m) if z[j] < 0), None)
        if e is None:
            break
        _, _, i = min((T[i][-1] / T[i][e], B[i], i) for i in range(m) if T[i][e] > 0)
        p = T[i][e]
        T[i] = [v / p for v in T[i]]
        nz = [(j, v) for j, v in enumerate(T[i]) if v]
        for row in [T[k] for k in range(m) if k != i] + [z]:
            f = row[e]
            if f:
                for j, v in nz:
                    row[j] -= f * v
        B[i] = e
    y = [Q(0)] * (n + m)
    for i, b in enumerate(B):
        y[b] = T[i][-1]
    return y[:n], z[n:n + m]


def least_factor(nv, E, x):
    """Least a with x/a in the matching polytope: by Edmonds' rows, and by an exact LP over matchings."""
    rows = max(sum(x[k] for k, e in enumerate(E) if v in e) for v in range(nv))
    for j in range(1, (nv - 1) // 2 + 1):
        for W in combinations(range(nv), 2 * j + 1):
            W = set(W)
            rows = max(rows, sum(x[k] for k, e in enumerate(E) if W >= set(e)) / j)
    ladj = {k: frozenset(l for l in range(len(E)) if l != k and set(E[k]) & set(E[l]))
            for k in range(len(E))}
    full = {k: frozenset(ladj) - ladj[k] - {k} for k in ladj}
    M = sorted(maximal_cliques(full), key=sorted)     # maximal matchings
    y, lam = simplex_max([[int(k in m) for k in range(len(E))] for m in M], x)
    # certificates, checked from scratch: lam covers x, y is feasible, the values agree
    assert all(v >= 0 for v in lam) and all(v >= 0 for v in y)
    assert all(sum(l for l, m in zip(lam, M) if k in m) >= x[k] for k in range(len(E)))
    assert all(sum(y[k] for k in m) <= 1 for m in M)
    lp = sum(lam)
    assert lp == sum(a * b for a, b in zip(x, y)) == rows
    return rows


def part_b():
    print("B. line graphs: least a with x/a in the matching polytope, against 1 + delta")
    K = lambda n: (n, list(combinations(range(n), 2)))
    petersen = (10, [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
                + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    prism = (6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (0, 3), (1, 4), (2, 5)])
    wheel = (6, [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)])
    rng = random.Random(530)
    for name, (nv, E), sharp in (("K3", K(3), True), ("K5", K(5), True), ("K7", K(7), True),
                                 ("K4", K(4), False), ("K6", K(6), False), ("prism", prism, False),
                                 ("W5", wheel, False), ("Petersen", petersen, False)):
        deg = max(sum(v in e for e in E) for v in range(nv))
        d = Q(1, deg)
        a = least_factor(nv, E, [d] * len(E))
        assert a <= 1 + d and (not sharp or a == 1 + d)
        worst = Q(0)
        for _ in range(6):
            w = [Q(rng.randint(1, 6)) for _ in E]
            top = max(sum(w[k] for k, e in enumerate(E) if v in e) for v in range(nv))
            x = [v / top for v in w]
            b = least_factor(nv, E, x)
            assert b <= 1 + max(x)
            worst = max(worst, b / (1 + max(x)))
        print(f"  {name}: x = 1/{deg}: least a = {a}, 1+delta = {1 + d}{' (equal)' if a == 1 + d else ''};"
              f" 6 random x: max a/(1+delta) = {worst}")


# ---- Part C: the closed forms in the proof of Theorem A, as power series --------------------------
def part_c():
    D = 14
    mul = lambda a, b: [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(D)]
    integ = lambda a: [Q(0)] + [a[n] / (n + 1) for n in range(D - 1)]

    def exp_series(k):
        out = [Q(1)]
        for n in range(1, D):
            out.append(out[-1] * k / n)
        return out
    print(f"C. closed forms, coefficients of t^0..t^{D - 1}")
    for r in range(2, 7):
        k = r - 1
        # f = (1 + k t)^(-1/k) by the binomial series; check f = 1 - int f^r
        f = [Q(1)]
        for n in range(1, D):
            f.append(f[-1] * (Q(-1, k) - (n - 1)) / n * k)
        p = f
        for _ in range(r - 1):
            p = mul(p, f)
        assert f == [Q(int(n == 0)) - v for n, v in enumerate(integ(p))]
        # moments of the tree size from its recursion: N = 1 + sum over points of k copies of N
        m = exp_series(k)
        assert m == [Q(int(n == 0)) + k * v for n, v in enumerate(integ(m))]
        m2 = mul(m, m)
        s = [Q(1)] + [Q(0)] * (D - 1)            # E N^2 = m^2 + int (k E N^2 + k(k-1) m^2)
        for _ in range(D):
            g = integ([k * a + k * (k - 1) * b for a, b in zip(s, m2)])
            s = [a + b for a, b in zip(m2, g)]
        total = [r * (a - b) + r * r * b for a, b in zip(s, m2)]      # r independent trees
        assert total == [(r * r + k * r) * a - k * r * b for a, b in zip(exp_series(2 * k), m)]
        print(f"  r={r}: f' = -f^r, f(0) = 1; E M^2 = {r * r + k * r} e^({2 * k}T) - {k * r} e^({k}T)")


# ---- Part D: simulation ---------------------------------------------------------------------------
def part_d():
    print("D. simulation (seeded, not a proof): accepted share of x_v, against 1 - f(T)")
    rng = random.Random(1989)
    for r, n, T, reps in ((2, 150, 3, 6), (3, 150, 3, 6), (2, 150, 1, 6), (3, 150, 1, 6)):
        got = 0
        for _ in range(reps):
            used = [bytearray(n) for _ in range(r)]
            # all points of the Poisson process in time order: total rate n^2 * (1/n)
            t = rng.expovariate(n)
            while t < T:
                a, b = rng.randrange(n), rng.randrange(n)
                q = (a, b, (a + b) % n)[:r]
                if not any(used[i][q[i]] for i in range(r)):
                    got += 1
                    for i in range(r):
                        used[i][q[i]] = 1
                t += rng.expovariate(n)
        share = got / (reps * n)
        pred = 1 - (1 + (r - 1) * T) ** (-1 / (r - 1))
        assert abs(share - pred) < 0.03
        print(f"  r={r} n={n} T={T}: simulated {share:.3f}, predicted {pred:.3f}")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    print("ALL CHECKS PASSED")
