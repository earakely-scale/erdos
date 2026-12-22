#!/usr/bin/env python3
"""TWOMAP (Erdős #530, BOUND P8c, t-840edb85d7): can a two-map signature carry a non-h-perfect atom?

Signatures (SIGFOLD §2.4):
  T  = {T_d1, T_d2}: x ~ y iff |x - y| in {d1, d2}                (d1 < d2 <= D0)
  TR = {T_d, R_s}:   x ~ y iff |x - y| = d or x + y = s            (d <= D0, s in {0, 1}: translating
                     U by t maps s to s + 2t, so s mod 2 is the only invariant)

For every connected U with |U| <= N0 (T: min U = 0, which loses nothing by translation invariance;
TR: U inside the window W below, which contains every connected U of size <= N0 that meets the
reflection axis region; see TWOMAP.md §2) the script

  1. keeps the candidate atoms: G[U] non-bipartite, 2-connected and without a clique cutset
     (a minimal non-h-perfect graph has none, by Chvátal's clique-cutset theorem);
  2. runs an exact odd-K4 subgraph search (a subdivision of K4 as a subgraph whose four triangles
     are odd cycles);
  3. tests h-perfection: STAB(G) facets are proposed by qhull, rationalised and checked exactly
     (validity, rank n of the tight stable sets), and each must be x_v >= 0 or a clique or an
     odd-hole row.  A facet that is none of these is reported as an atom certificate.

Asserts that both tests find nothing (0 odd-K4s, 0 non-h-perfect graphs).
Standard library + scipy (ConvexHull, proposals only).  Refuses -O.
"""
import sys
import time
import resource
from fractions import Fraction as Fr
from itertools import combinations

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

D0 = 7
N0 = 9


# ---------------------------------------------------------------- graphs on finite U

def graph(U, adjfn):
    U = sorted(U)
    n = len(U)
    adj = [0] * n
    for i, j in combinations(range(n), 2):
        if adjfn(U[i], U[j]):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    return adj


def connected(adj, mask):
    if mask == 0:
        return True
    start = mask & -mask
    seen = start
    frontier = start
    while frontier:
        v = (frontier & -frontier).bit_length() - 1
        frontier &= frontier - 1
        new = adj[v] & mask & ~seen
        seen |= new
        frontier |= new
    return seen == mask


def bipartite(adj):
    n = len(adj)
    col = [-1] * n
    for s in range(n):
        if col[s] >= 0:
            continue
        col[s] = 0
        st = [s]
        while st:
            v = st.pop()
            for u in range(n):
                if adj[v] >> u & 1:
                    if col[u] < 0:
                        col[u] = 1 - col[v]
                        st.append(u)
                    elif col[u] == col[v]:
                        return False
    return True


def cliques(adj):
    n = len(adj)
    out = []

    def ext(K, cand, start):
        out.append(K)
        for v in range(start, n):
            if cand >> v & 1:
                ext(K | (1 << v), cand & adj[v], v + 1)
    ext(0, (1 << n) - 1, 0)
    return out[1:]


def candidate(adj):
    """non-bipartite, 2-connected (no cut vertex) and no clique cutset"""
    n = len(adj)
    full = (1 << n) - 1
    if bipartite(adj):
        return False
    for K in cliques(adj):
        if not connected(adj, full & ~K):
            return False
    return True


# ---------------------------------------------------------------- connected-set enumeration (ESU)

def esu(nbrs, root, nmax, out):
    """Wernicke's ESU: every connected set containing root, other elements > root, size <= nmax,
    each exactly once.  Neighbour lists are deduplicated first: ESU needs simple adjacency lists, and
    a raw list may repeat a vertex (e.g. in TR with d=s=1, v=0 the reflection 1-0 equals 0+d)."""
    raw = nbrs

    def nbrs(v):
        return list(dict.fromkeys(raw(v)))

    def rec(S, NS, ext):
        out.append(S)
        if len(S) == nmax:
            return
        ext = list(ext)
        while ext:
            w = ext.pop()
            excl = [u for u in nbrs(w) if u > root and u not in S and u not in NS]
            rec(S | {w}, NS | set(nbrs(w)), ext + excl)
    rec(frozenset([root]), set(nbrs(root)) | {root}, [u for u in nbrs(root) if u > root])


# ---------------------------------------------------------------- odd-K4 subgraph search

def simple_paths(adj, a, b, forbid):
    """all simple paths a..b (as (mask of interior, length)) avoiding forbid"""
    res = []

    def dfs(v, mask, L):
        for u in range(len(adj)):
            if adj[v] >> u & 1 and not (mask >> u & 1):
                if u == b:
                    res.append((mask & ~(1 << a), L + 1))
                elif not (forbid >> u & 1):
                    dfs(u, mask | (1 << u), L + 1)
    dfs(a, (1 << a), 0)
    return res


def has_odd_k4(adj):
    n = len(adj)
    deg = [bin(a).count("1") for a in adj]
    big = [v for v in range(n) if deg[v] >= 3]
    for Bv in combinations(big, 4):
        bm = sum(1 << v for v in Bv)
        pairs = list(combinations(range(4), 2))
        P = {}
        for (i, j) in pairs:
            a, b = Bv[i], Bv[j]
            P[(i, j)] = simple_paths(adj, a, b, bm & ~(1 << a) & ~(1 << b))
        # triangles of K4: (0,1,2),(0,1,3),(0,2,3),(1,2,3); choose 6 internally disjoint paths
        order = pairs

        def rec(k, used, par):
            if k == 6:
                tri = [((0, 1), (1, 2), (0, 2)), ((0, 1), (1, 3), (0, 3)),
                       ((0, 2), (2, 3), (0, 3)), ((1, 2), (2, 3), (1, 3))]
                return all((par[x] + par[y] + par[z]) % 2 == 1 for x, y, z in tri)
            e = order[k]
            for (m, L) in P[e]:
                if m & used:
                    continue
                par[e] = L
                if rec(k + 1, used | m, par):
                    return True
            return False
        if rec(0, 0, {}):
            return True
    return False


# ---------------------------------------------------------------- exact h-perfection via STAB facets

def stable_sets(adj):
    n = len(adj)
    out = []

    def ext(S, cand, start):
        out.append(S)
        for v in range(start, n):
            if cand >> v & 1:
                ext(S | (1 << v), cand & ~adj[v] & ~(1 << v), v + 1)
    ext(0, (1 << n) - 1, 0)
    return out


def rank01(sets, n):
    rows = [[Fr((S >> k) & 1) for k in range(n)] for S in sets]
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                f = rows[i][col] / rows[r][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def is_induced_odd_hole(adj, K):
    vs = [v for v in range(len(adj)) if K >> v & 1]
    if len(vs) < 5 or len(vs) % 2 == 0:
        return False
    if any(bin(adj[v] & K).count("1") != 2 for v in vs):
        return False
    return connected(adj, K)


def h_facet_report(adj):
    """returns None if every STAB facet is a nonneg / clique / odd-hole row; else the bad facet"""
    import numpy as np
    from scipy.spatial import ConvexHull
    n = len(adj)
    iss = stable_sets(adj)
    pts = np.array([[(S >> u) & 1 for u in range(n)] for S in iss], dtype=float)
    hull = ConvexHull(pts)
    seen = set()
    for eq in hull.equations:
        nrm, off = eq[:-1], eq[-1]
        if off > -1e-9:          # facets through the origin (a vertex of STAB): the x_v >= 0 rows
            continue
        w = tuple(Fr(float(t / -off)).limit_denominator(1000) for t in nrm)
        if w in seen:
            continue
        seen.add(w)
        assert min(w) >= 0, w
        top = max(sum(w[u] for u in range(n) if S >> u & 1) for S in iss)
        assert top == 1, ("rationalisation", w, top)
        tight = [S for S in iss if sum(w[u] for u in range(n) if S >> u & 1) == 1]
        assert rank01(tight, n) == n, ("not a facet", w)
        K = sum(1 << v for v in range(n) if w[v] != 0)
        vals = set(x for x in w if x != 0)
        clique = vals == {1} and all(adj[u] >> v & 1 for u in range(n) for v in range(n)
                                     if u != v and K >> u & 1 and K >> v & 1)
        k = bin(K).count("1")
        hole = vals == {Fr(2, k - 1)} and is_induced_odd_hole(adj, K) if k >= 5 else False
        if not (clique or hole):
            return w
    return None


# ---------------------------------------------------------------- main

def run_family(name, pairs_iter, log):
    tot = cand = 0
    seen = set()
    for label, adjfn, nbrs, roots in pairs_iter:
        sets = []
        for r in roots:
            esu(nbrs, r, N0, sets)
        assert len(set(sets)) == len(sets), (label, "ESU emitted a set twice")
        c_here = 0
        for U in sets:
            tot += 1
            adj = graph(U, adjfn)
            key = (len(adj), tuple(adj))
            if key in seen:
                continue
            seen.add(key)
            if not candidate(adj):
                continue
            cand += 1
            c_here += 1
            assert not has_odd_k4(adj), (label, sorted(U))
            bad = h_facet_report(adj)
            assert bad is None, (label, sorted(U), bad)
        log(f"  {name} {label}: connected sets {len(sets)}, new candidate atoms {c_here}")
    return tot, cand


def main():
    global N0
    import argparse
    ap = argparse.ArgumentParser(description="TWOMAP exhaustive two-map search")
    ap.add_argument("--n0", type=int, default=9, help="max |U| (default 9; 10 takes ~12-20 min, see twomap_n10.log)")
    N0 = ap.parse_args().n0
    if not 3 <= N0 <= 12:
        ap.error("--n0 must be in 3..12")
    t0 = time.time()
    out = []

    def log(s):
        print(s, flush=True)
    log(f"TWOMAP: D0={D0}, N0={N0}")
    # regression: TR with d=s=1 has the coincident edge 0~1 (reflection 1-0 = translation 0+1);
    # nb(0) = [-1, 1, 1] raw.  ESU from root 0 with n0=3 must give each set once.
    reg = []
    esu(lambda v: [v - 1, v + 1, 1 - v], 0, 3, reg)
    assert sorted(map(sorted, reg)) == [[0], [0, 1], [0, 1, 2]], sorted(map(sorted, reg))
    log(f"regression (TR d=s=1, coincident edge, root 0, n0=3): {len(reg)} distinct sets, no repeats")
    log("signature T = {T_d1, T_d2}, d1 < d2 <= D0, connected U with min U = 0, |U| <= N0")

    def fam_T():
        for d1 in range(1, D0 + 1):
            for d2 in range(d1 + 1, D0 + 1):
                D = (d1, d2)
                yield (f"d=({d1},{d2})", lambda x, y, D=D: abs(x - y) in D,
                       lambda v, D=D: [v + e for e in D] + [v - e for e in D], [0])
    tT, cT = run_family("T", fam_T(), log)
    log(f"T total: {tT} connected sets, {cT} distinct candidate atoms tested; among the tested candidates odd-K4 found 0, non-h-perfect 0")

    log("signature TR = {T_d, R_s}, d <= D0, s in {0,1}, connected U inside [-W, W], W = N0*D0 + D0 + 1, |U| <= N0")
    W = N0 * D0 + D0 + 1

    def fam_TR():
        for d in range(1, D0 + 1):
            for s in (0, 1):
                def nb(v, d=d, s=s):
                    r = [u for u in (v - d, v + d) if -W <= u <= W]
                    if s - v != v and -W <= s - v <= W:
                        r.append(s - v)
                    return r
                yield (f"d={d},s={s}", lambda x, y, d=d, s=s: abs(x - y) == d or x + y == s, nb,
                       range(-W, W + 1))
    tR, cR = run_family("TR", fam_TR(), log)
    log(f"TR total: {tR} connected sets, {cR} distinct candidate atoms tested; among the tested candidates odd-K4 found 0, non-h-perfect 0")
    log("RESULT: no tested candidate atom (non-bipartite, no clique cutset) is non-h-perfect or contains an odd-K4, in either two-map signature in this range")
    ru = resource.getrusage(resource.RUSAGE_SELF)
    print(f"# runtime {time.time() - t0:.1f} s, peak RSS {ru.ru_maxrss // 1024} MB", file=sys.stderr)


if __name__ == "__main__":
    main()
