#!/usr/bin/env python3
"""Red-team attack A1b on Lemma 1 (upper-push NOTES.md) on larger graphs.

redteam_lemma1.py is exhaustive on all graphs with at most 5 vertices, but its
worst case is the clique, whose priority rule needs about 1/q vertices to
approach sup_n = q/(2-q).  Here the adversary uses graphs on up to 12 vertices
(cliques, complements of cycles and of the Petersen graph, Paley(13) minus a
vertex, Kneser K(5,2), powers of cycles, random G(n, 1/2) and G(n, 4/5)) and
alternates
  * rule ascent: each retained set R picks the independent S maximising
    sum_{v in S} w_v p_v (a maximum-weight independent set by bitmask DP),
    which never lowers sum w p^2 since that objective is convex in the rule;
  * weight LP: max{sum w_v p_v^2 : w >= 0, w(I) <= 1 for all maximal
    independent I} (scipy HiGHS),
from several priority-order starts.  Marginals are exact sums over all 2^n
retained sets (floats); the best case per (family, q) is recomputed exactly in
rational arithmetic with the weights rounded to rationals.
Run: python3 -B redteam_lemma1_large.py [seed=1]
"""
import itertools
import random
import sys
from fractions import Fraction as Fr

from scipy.optimize import linprog

QS = [Fr(1, 10), Fr(1, 5), Fr(1, 3), Fr(1, 2), Fr(4, 5)]


def d(q):
    return q * (2 + q ** 3) / 3


def graph_from_edges(n, edges):
    adj = [0] * n
    for a, b in edges:
        if a != b:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    return adj


def complement(n, adj):
    full = (1 << n) - 1
    return [(full ^ adj[v]) & ~(1 << v) for v in range(n)]


def families(rng):
    fam = []
    for n in (6, 8, 10, 12):
        fam.append((f"K{n}", graph_from_edges(n, itertools.combinations(range(n), 2))))
    for n in (7, 9, 11):
        cyc = graph_from_edges(n, [(i, (i + 1) % n) for i in range(n)])
        fam.append((f"complement of C{n}", complement(n, cyc)))
    pet = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [
        (i, i + 5) for i in range(5)]
    fam.append(("complement of Petersen", complement(10, graph_from_edges(10, pet))))
    fam.append(("Petersen", graph_from_edges(10, pet)))
    sq = {(x * x) % 13 for x in range(1, 13)}
    pal = graph_from_edges(12, [(a, b) for a in range(12) for b in range(a + 1, 12) if (b - a) % 13 in sq])
    fam.append(("Paley(13) minus a vertex", pal))
    pairs = list(itertools.combinations(range(5), 2))
    kn = graph_from_edges(10, [(i, j) for i in range(10) for j in range(i + 1, 10)
                               if not set(pairs[i]) & set(pairs[j])])
    fam.append(("Kneser K(5,2)", kn))
    fam.append(("complement of Kneser K(5,2)", complement(10, kn)))
    for n, r in ((10, 2), (12, 3), (11, 2)):
        fam.append((f"C{n}^{r}", graph_from_edges(n, [(i, (i + k) % n) for i in range(n) for k in range(1, r + 1)])))
    for n, pe in ((10, 0.5), (12, 0.5), (10, 0.8), (12, 0.8), (12, 0.9)):
        for t in range(2):
            e = [(a, b) for a in range(n) for b in range(a + 1, n) if rng.random() < pe]
            fam.append((f"G({n},{pe}) #{t}", graph_from_edges(n, e)))
    return fam


def nverts(adj):
    return len(adj)


def maximal_sets(adj):
    n = len(adj)
    out = []

    def rec(R, P, X):
        if not P and not X:
            out.append(R)
            return
        # Bron-Kerbosch on the complement graph (independent sets)
        for v in list(range(n)):
            if not P >> v & 1:
                continue
            nonnb = ~adj[v] & ~(1 << v)
            rec(R | 1 << v, P & nonnb, X & nonnb)
            P &= ~(1 << v)
            X |= 1 << v

    rec(0, (1 << n) - 1, 0)
    return out


def dp_rule(adj, c):
    """sel[R] = a maximum c-weight independent subset of R, for all R."""
    n = len(adj)
    size = 1 << n
    f = [0.0] * size
    sel = [0] * size
    closed = [adj[v] | 1 << v for v in range(n)]
    for R in range(1, size):
        v = (R & -R).bit_length() - 1
        a = R & ~(1 << v)
        b = R & ~closed[v]
        take = c[v] + f[b]
        if take >= f[a] and c[v] > 0:
            f[R] = take
            sel[R] = sel[b] | 1 << v
        else:
            f[R] = f[a]
            sel[R] = sel[a]
    return sel


def marginals(n, sel, weights_by_size, popc):
    p = [0.0] * n
    for R in range(1, 1 << n):
        pr = weights_by_size[popc[R]]
        S = sel[R]
        while S:
            v = (S & -S).bit_length() - 1
            p[v] += pr
            S &= S - 1
    return p


def exact_marginals(n, sel, q):
    p = [Fr(0)] * n
    for R in range(1, 1 << n):
        k = bin(R).count("1")
        pr = q ** k * (1 - q) ** (n - k)
        S = sel[R]
        while S:
            v = (S & -S).bit_length() - 1
            p[v] += pr
            S &= S - 1
    return p


def lp_weights(n, msets, c):
    A = [[1.0 if I >> v & 1 else 0.0 for v in range(n)] for I in msets]
    res = linprog([-x for x in c], A_ub=A, b_ub=[1.0] * len(msets), bounds=[(0, None)] * n,
                  method="highs")
    return list(res.x), -res.fun


def attack(adj, q, rng, starts=6):
    n = len(adj)
    qf = float(q)
    popc = [bin(R).count("1") for R in range(1 << n)]
    wbs = [qf ** k * (1 - qf) ** (n - k) for k in range(n + 1)]
    msets = maximal_sets(adj)
    best = (-1.0, None, None)
    for s in range(starts):
        w = [1.0] * n
        c = [1.0 + rng.random() for _ in range(n)]  # random priority start
        sel = dp_rule(adj, c)
        last = -1.0
        for _ in range(60):
            p = marginals(n, sel, wbs, popc)
            w, val = lp_weights(n, msets, [x * x for x in p])
            if val <= last + 1e-13:
                break
            last = val
            sel = dp_rule(adj, [w[v] * p[v] for v in range(n)])
        if last > best[0]:
            best = (last, w, sel)
    val, w, sel = best
    # exact recheck with rational weights
    wq = [Fr(x).limit_denominator(10 ** 6) for x in w]
    pq = exact_marginals(n, sel, q)
    lhs = sum(a * b * b for a, b in zip(wq, pq))
    aw = max(sum(wq[v] for v in range(n) if I >> v & 1) for I in msets)
    return lhs / (d(q) * aw)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    rng = random.Random(seed)
    fam = families(rng)
    print("max ratio sum w p^2 / (d(q) alpha_w) found (exact recheck); columns q =",
          " ".join(str(q) for q in QS), flush=True)
    print(f"{'clique limit q/(2-q)/d(q)':34s}" + " ".join(f"{float(q / (2 - q) / d(q)):.6f}" for q in QS))
    worst = {q: Fr(0) for q in QS}
    for name, adj in fam:
        row = []
        for q in QS:
            r = attack(adj, q, rng)
            assert r <= 1, ("Lemma 1 violated", name, q, r)
            worst[q] = max(worst[q], r)
            row.append(r)
        print(f"{name:34s}" + " ".join(f"{float(r):.6f}" for r in row), flush=True)
    print(f"{'max over families':34s}" + " ".join(f"{float(worst[q]):.6f}" for q in QS))
    print("violations: 0")


if __name__ == "__main__":
    main()
