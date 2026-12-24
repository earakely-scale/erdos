"""MOBTERM_LK3: the k=11 Möbius core at level L=12. Run python3 -B mobterm_lk3.py.

Imports mobterm, mobterm_lk and mobterm_lk2 unchanged. Rule (1)'s vertex test
(n-1)R < 3T5 fails at L=12; here it is replaced by the exact loads it bounds,
and the (T3) difference bound by an independent-seed bound (MOBTERM_LK3 §2).
"""
import resource
import sys
import time
from collections import Counter
from itertools import combinations
from math import comb

import mobterm
import mobterm_lk
import mobterm_lk2

K = 11
LEVEL = 12


WITNESS_11 = (2260, 18808, 20527)


def heavy_pairs(sites, sums, diffs, T):
    """Pairs {a<b} of X in at least T four-sets on X (same count as mobterm_lk2.exact_pair_load)."""
    xs = set(sites)
    out = []
    for a in sites:
        for b in sites:
            if a < b:
                g = b - a
                if sums[a + b] - 1 + diffs[g] - 1 - (2 * b - a in xs) - (2 * a - b in xs) >= T:
                    out.append((a, b))
    return sorted(out)


def edge_free_pair_load(sites, edges, a, b):
    """Four-sets {a,b,c,d} on X (c+d=a+b, or a+d=b+c) containing no edge of `edges`, enumerated."""
    X = set(sites)
    quads = set()
    for c in sites:
        for d in (a + b - c, c + (b - a)):
            if d in X and len({a, b, c, d}) == 4:
                quads.add(frozenset((a, b, c, d)))
    return sum(1 for q in quads
               if not any(frozenset(p) in edges for p in combinations(sorted(q), 2)))


def host_indices(sites, D, sums, diffs, L):
    """The padding of MOBTERM_LK §1 at a prescribed level L (choose_level's body, without the search)."""
    W = max(map(abs, sites))
    B = 4 * (W + D) + 1
    T4 = mobterm.thresholds(L, "final")[3]
    counts = (sums[0], sums[5], diffs[1], diffs[D])
    m = sum(max(0, T4 - c) for c in counts)
    indices = mobterm.sidon_et(m)
    top = max(indices, default=0)
    H = max(W, 343 + D, 2 * B * top + D)
    return B, [i + top for i in indices], H


def nonedge_counts(sites, edges):
    """Sum and positive-difference multiplicities over the nonedge pairs of X."""
    xs = sorted(sites)
    s, d = Counter(), Counter()
    for i, a in enumerate(xs):
        for b in xs[i + 1:]:
            if frozenset((a, b)) not in edges:
                s[a + b] += 1
                d[b - a] += 1
    return s, d


def seed_loss_matching(sites, edges, d):
    """A matching in G[V(P_d)], P_d the pairs {x, x+d} of X. An independent S misses an endpoint
    of every matching edge (distinct vertices), and each missed vertex lies in a pair of P_d, each
    pair having two vertices: so at least ceil(|M|/2) pairs of P_d are not inside S."""
    X = set(sites)
    P = [x for x in sorted(X) if x + d in X]
    V = {v for x in P for v in (x, x + d)}
    used, M = set(), []
    for e in sorted(tuple(sorted(e)) for e in edges if e <= V):
        if used.isdisjoint(e):
            M.append(e)
            used.update(e)
    assert all(frozenset(e) in edges for e in M) and len(used) == 2 * len(M)
    return len(P), len(M)


def seed_exact(sites, edges, d):
    """[exact computation, HiGHS MILP] max over independent S of #{x : x, x+d in S}, with the
    optimal S replayed (independent, count recomputed). The upper bound is HiGHS's optimality."""
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    X = set(sites)
    P = [x for x in sorted(X) if x + d in X]
    V = sorted({v for x in P for v in (x, x + d)})
    idx = {v: i for i, v in enumerate(V)}
    EV = sorted(tuple(sorted(e)) for e in edges if e <= set(V))
    nv, npairs = len(V), len(P)
    A = lil_matrix((len(EV) + 2 * npairs, nv + npairs))
    for r, (a, b) in enumerate(EV):
        A[r, idx[a]] = A[r, idx[b]] = 1
    for j, x in enumerate(P):
        r = len(EV) + 2 * j
        A[r, nv + j] = A[r + 1, nv + j] = 1
        A[r, idx[x]] = A[r + 1, idx[x + d]] = -1
    c = np.zeros(nv + npairs)
    c[nv:] = -1
    ub = np.r_[np.ones(len(EV)), np.zeros(2 * npairs)]
    res = milp(c, constraints=LinearConstraint(A.tocsr(), -np.inf, ub),
               integrality=np.ones(nv + npairs), bounds=Bounds(0, 1))
    assert res.status == 0
    S = {V[i] for i in range(nv) if res.x[i] > 0.5}
    assert all(not e <= S for e in edges)
    value = sum(1 for x in P if x in S and x + d in S)
    assert value == round(-res.fun)
    return value


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    mobterm_lk.check_record_exceptions()
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = 9 * (K + 10) + 2
    Wk = (3 + 9 * (K + 12)) * D
    assert len(sites) == 2473 and sums_used == [0, 5] and lengths == [1, D]
    assert all(3 * D <= abs(x) < Wk for x in sites)
    sums, diffs = mobterm_lk.site_counts(sites)
    n = len(sites)
    R = max(sums.values()) + max(diffs.values())

    # Consistency: at the level rule (1) picks, host_indices reproduces choose_level.
    L13, B13, ind13, _ = mobterm_lk.choose_level(sites, D, sums, diffs)
    assert L13 == LEVEL + 1 and host_indices(sites, D, sums, diffs, L13)[:2] == (B13, ind13)

    L = LEVEL
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    B, indices, H = host_indices(sites, D, sums, diffs, L)
    A = L ** 16 // 12
    assert R < T4 and 4 * H < A and not (n - 1) * R < 3 * T5   # only the vertex test of (1) fails
    mobterm_lk.check_band(indices)
    C, I, rec, pads, cls, shift, dummy = mobterm_lk.separated_host(sites, D, L, B, indices)
    pad_counts = {key: len(pads[key]) for key in rec}
    core_counts = {key: len(cls[key]) for key in rec}
    print(f"k={K} L={L} n={n} D={D} B={B} T1..T5={T1},{T2},{T3},{T4},{T5} A={A} 4H={4 * H}")
    print(f"pad pairs={len(indices)} per class {pad_counts}, X edges per class {core_counts}, "
          f"|C|={len(C)}, shift={shift}, dummy={dummy}", flush=True)

    expected = {frozenset(pair): key for key in rec for pair in cls[key] + pads[key]}
    assert len(expected) == sum(len(cls[key]) + len(pads[key]) for key in rec)
    assert all(mobterm.relation(*edge, 5, D) == [key] for edge, key in expected.items())
    assert all(len(cls[key]) + len(pads[key]) == T4 for key in rec)
    degrees = Counter(v for edge in expected for v in edge)
    assert max(degrees.values()) == 4 < T1 and degrees[dummy] == 0

    # Every four-set of U touching a pad contains a designated edge (exhaustive sort).
    mobterm_lk.check_pad_quads(sorted(set(C) - set(I)), sums, cls, pads)
    # The four Yes queries, lexicographically first and eligible in turn, insert exactly their classes.
    mobterm_lk.check_queries(C, I, rec, expected, T4)
    print(f"  query certificate: four Yes queries in lexicographic order, each inserting exactly its "
          f"class of {T4} edges; no four-set with a recorded site left", flush=True)

    # Exact-load test in place of rule (1)'s R and (n-1)R/3: all four-sets on X (edge-free or not).
    vload = mobterm_lk2.exact_vertex_loads(sites, sums)
    pload = mobterm_lk2.exact_pair_load(sites, sums, diffs)
    assert pload < T4 and vload < T5
    print(f"exact loads on X: max four-sets through one pair={pload} < T4={T4}, "
          f"through one site={vload} < T5={T5}", flush=True)

    # Components: X's edges are the induced four-relation graph; pads are disjoint edges; dummy isolated.
    X = set(sites)
    on_x = {e for e in expected if e <= X}
    assert len(on_x) == len(expected) - len(indices) == sum(core_counts.values())
    induced = {frozenset((a, b)) for a in X for b in X
               if a < b and mobterm.relation(a, b, 5, D)}
    assert on_x == induced
    pad_vertices = [v for e in expected if not e <= X for v in e]
    assert len(pad_vertices) == len(set(pad_vertices)) == 2 * len(indices)
    assert set(pad_vertices).isdisjoint(X)
    assert set(C) - set(I) == X | set(pad_vertices) | {dummy}
    print(f"  terminal graph: {len(expected)} edges = {len(on_x)} induced four-relation edges on X "
          f"+ {len(indices)} disjoint pad edges; isolated dummy; max degree 4", flush=True)

    # Terminal estimates (T0)-(T4) of MOBTERM_LK §4 at L=12, with (T3) in nonedge form.
    NU = len(C) - len(I)
    J, Q4 = 12 * L ** 2, 24 * L ** 11
    sne, dne = nonedge_counts(sites, on_x)
    assert 2 * T4 <= NU <= 130 * L ** 2
    assert NU <= 24 * L ** 8 and 8 * L <= 12 * (NU + 8)
    assert NU * T5 <= 4 * Q4
    assert NU ** 4 <= 1040 ** 2 * L ** 25
    assert comb(NU, 2) <= 4 * Q4
    assert NU ** 2 <= 96 * 24 ** 3 * L ** 14
    assert 2 * max(max(sums.values()), 4) + 3 <= J
    assert not max(max(diffs.values()), 4) + 1 <= J          # the all-pairs (T3) bound fails at L=12
    (d1, top1), (d2, top2) = dne.most_common(2)
    assert d1 == 9 * D and top1 == diffs[d1] == max(diffs.values()) and top2 + 1 <= J
    npairs, msize = seed_loss_matching(sites, on_x, d1)
    seed_bound = npairs - (msize + 1) // 2
    assert npairs == top1 and max(seed_bound, top2, 4) + 1 <= J
    assert 2 * max(max(sne.values()), 4) + 3 <= J
    print(f"(T3): J={J}; all pairs r_s={max(sums.values())}, r_d={max(diffs.values())} at d={d1}=9D "
          f"(r_d+1 > J); next nonedge difference multiplicity {top2} at d={d2}; at d=9D a matching of "
          f"{msize} edges in G[V(P)] gives seed multiplicity <= {npairs}-{(msize + 1) // 2}={seed_bound}; "
          f"so every independent seed has difference multiplicity <= {max(seed_bound, top2, 4) + 1} <= J; "
          f"N_U={NU} <= 130L^2={130 * L ** 2}", flush=True)
    exact = seed_exact(sites, on_x, d1)
    print(f"  [MILP remark] exact max over independent S of difference-9D pairs inside S: {exact}",
          flush=True)

    # Levels below 12: edge-free four-sets on X through one pair, with G[X] the induced graph.
    T4_11 = mobterm.thresholds(LEVEL - 1, "final")[3]
    cand = heavy_pairs(sites, sums, diffs, T4_11)
    loads = sorted((edge_free_pair_load(sites, on_x, a, b), a, b) for a, b in cand)
    top, a, b = loads[-1]
    assert (top, a, b) == WITNESS_11 and b - a == 9 * D and frozenset((a, b)) not in on_x
    assert all(top >= mobterm.thresholds(L0, "final")[3] for L0 in range(7, LEVEL))
    print(f"L<=11: {len(cand)} pairs of X lie in >= T4(11)={T4_11} four-sets on X; the most edge-free "
          f"is ({a}, {b}), difference 9D, in {top} edge-free four-sets on X (max over pairs of all four-sets: {pload})", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
