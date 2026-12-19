"""COVER (Erdos #530, PRIORITY part P2, task t-da4d3209a9): realised minimal
non-h-perfect graphs have unbounded size.

Family F(a, b), a, b odd >= 3: K4 on branch vertices 0,1,2,3 with the direct edges
01, 02, 13, 23, while the perfect matching {03, 12} is subdivided into paths of
lengths a (0 -> 3) and b (1 -> 2).  n = a + b + 2, m = a + b + 4, max degree 3.

For each member the script checks, exactly:
  (H)  x (1/3 on branch vertices; 2/3, 1/3, ... along each path, starting next to
       the path's first end) satisfies every clique and odd-hole row; the n rows
       tight at x have full rank, so x is a fractional vertex of H(G); with w the sum
       of the tight rows, w.x > alpha_w (alpha_w by an exact branch/path DP, and by
       census.check_point for n <= CHECK_POINT_MAX).
  (M)  every vertex-deleted subgraph reduces to nothing under series-parallel
       reductions (no K4 minor), the paper input for minimality;
       for n <= CLIP_MAX also directly: realize.clip finds every G - v h-perfect.
  (R)  realisability as an edge subset (REALIZE.md): the explicit two-pair
       construction for (a, b) = (2d - 1, 2d + 3) is verified by realize.verify for
       2 <= d <= DMAX; realize.search finds witnesses in modes (a) and (b) for every
       member with n <= SEARCH_MAX (mode (a): n <= SEARCH_MAX_A).
  (C)  consistency with realize.py on the n <= 8 census: census_minimal reproduces
       M1-M26, F(3,3) = M16, and every triangle-free odd-K4 subdivision among
       all graphs on <= 8 vertices is listed with its census status.
Stdlib only, Fraction arithmetic, refuses to run without assertions.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upper-marginal-sharp" / "terminal"))
import realize                                   # noqa: E402  (imported, not copied)
from realize import MODES, Span, all_graphs, canon, check_point, nbrs, popcount, to_graph6  # noqa: E402

CHECK_POINT_MAX = 22
CLIP_MAX = 12
SEARCH_MAX = 20
SEARCH_MAX_A = 16
NMAX = 40
DMAX = 60


def family(a, b):
    """adjacency bitmasks and the two paths (vertex lists, ends included)."""
    assert a % 2 and b % 2 and a >= 3 and b >= 3
    edges = [(0, 1), (0, 2), (1, 3), (2, 3)]
    n, paths = 4, []
    for u, v, L in ((0, 3, a), (1, 2, b)):
        path = [u] + list(range(n, n + L - 1)) + [v]
        n += L - 1
        edges += list(zip(path, path[1:]))
        paths.append(path)
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj, paths


def the_point(adj, paths):
    n = len(adj)
    x = [Fraction(1, 3)] * n
    for path in paths:
        for i, v in enumerate(path[1:-1]):
            x[v] = Fraction(2, 3) if i % 2 == 0 else Fraction(1, 3)
    return x


def cycles_of_subdivision(paths, adj):
    """the 7 cycles of a K4 subdivision, as vertex sets (direct edges are paths of length 1)."""
    P = {(0, 1): [0, 1], (0, 2): [0, 2], (1, 3): [1, 3], (2, 3): [2, 3],
         (0, 3): paths[0], (1, 2): paths[1]}

    def seg(u, v):
        return P[(u, v)] if (u, v) in P else P[(v, u)][::-1]

    out = []
    for cyc in ((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3),
                (0, 1, 3, 2), (0, 1, 2, 3), (0, 2, 1, 3)):
        vs = []
        for u, v in zip(cyc, cyc[1:] + cyc[:1]):
            vs += seg(u, v)[:-1]
        assert len(set(vs)) == len(vs)
        out.append(vs)
    return out


def is_induced_cycle(vs, adj):
    S = set(vs)
    return all(bin(adj[v] & sum(1 << u for u in S)).count("1") == 2 for v in vs)


def rows_of(adj, paths):
    """every clique row (edges; triangle-free) and odd-hole row, as (support, bound).
    Holes: every induced cycle of a subdivided K4 is one of its 7 cycles."""
    n = len(adj)
    rows = [((u, v), 1) for u, v in combinations(range(n), 2) if adj[u] >> v & 1]
    for C in cycles_of_subdivision(paths, adj):
        if len(C) % 2 and len(C) >= 5 and is_induced_cycle(C, adj):
            rows.append((tuple(C), (len(C) - 1) // 2))
    return rows


def rank(vectors, n):
    return len(Span(n).rows) if not vectors else _rank(vectors, n)


def _rank(vectors, n):
    span = Span(n)
    r = 0
    for vec in vectors:
        new = span.add(vec)
        if new is not None:
            span, r = new, r + 1
    return r


def alpha_dp(adj, paths, w):
    """max weight stable set: try all stable choices on the 4 branch vertices, then
    an exact DP along each path interior."""
    best = None
    for mask in range(16):
        B = [v for v in range(4) if mask >> v & 1]
        if any(adj[u] >> v & 1 for u, v in combinations(B, 2)):
            continue
        val = sum(w[v] for v in B)
        for path in paths:
            inner = path[1:-1]
            banned = {path[1]} if path[0] in B else set()
            if path[-1] in B:
                banned.add(path[-2])
            take, skip = float("-inf"), 0             # best ending with last taken / not
            for v in inner:
                t = (skip + w[v]) if v not in banned else float("-inf")
                take, skip = t, max(take, skip)
            val += max(take, skip)
        best = val if best is None else max(best, val)
    return best


def sp_reducible(n, edges):
    """True iff the multigraph reduces to nothing by deleting vertices of degree <= 1,
    suppressing degree-2 vertices and merging parallel edges: i.e. it has no K4 minor."""
    from collections import Counter
    E = Counter(tuple(sorted(e)) for e in edges)
    V = set(range(n)) if isinstance(n, int) else set(n)
    changed = True
    while changed:
        changed = False
        for e in list(E):                          # parallel edges -> one
            if E[e] > 1:
                E[e] = 1
                changed = True
            if e[0] == e[1]:
                del E[e]
                changed = True
        deg = {v: 0 for v in V}
        for (u, v) in E:
            deg[u] += 1
            deg[v] += 1
        for v in list(V):
            if deg[v] <= 1:
                V.remove(v)
                for e in [e for e in E if v in e]:
                    del E[e]
                changed = True
                break
            if deg[v] == 2:
                (e1, e2) = [e for e in E if v in e]
                a = e1[0] if e1[1] == v else e1[1]
                c = e2[0] if e2[1] == v else e2[1]
                del E[e1], E[e2]
                V.remove(v)
                if a != c:
                    E[tuple(sorted((a, c)))] += 1
                changed = True
                break
    return not V


def check_member(a, b, log):
    adj, paths = family(a, b)
    n = len(adj)
    assert max(popcount(m) for m in adj) == 3
    assert not any(adj[u] & adj[v] for u, v in combinations(range(n), 2) if adj[u] >> v & 1), "triangle"
    x = the_point(adj, paths)
    rows = rows_of(adj, paths)
    holes7 = cycles_of_subdivision(paths, adj)
    assert all(is_induced_cycle(C, adj) for C in holes7[:4])   # the four faces
    assert all(len(C) % 2 for C in holes7[:4]) and not any(len(C) % 2 for C in holes7[4:])
    for S, bnd in rows:
        assert sum(x[v] for v in S) <= bnd
    tight = [S for S, bnd in rows if sum(x[v] for v in S) == bnd]
    vecs = [tuple(int(v in S) for v in range(n)) for S in tight]
    assert _rank(vecs, n) == n, "tight rows do not determine x"
    assert any(xi.denominator > 1 for xi in x)
    w = [sum(vec[v] for vec in vecs) for v in range(n)]
    val = sum(wi * xi for wi, xi in zip(w, x))
    al = alpha_dp(adj, paths, w)
    assert val > al
    if n <= CHECK_POINT_MAX:                       # independent re-check (all holes, brute alpha)
        nb = nbrs(adj)
        v2, a2 = check_point(range(n), nb, dict(enumerate(x)), dict(enumerate(w)))
        assert (v2, a2) == (val, al)
    E = [(u, v) for u, v in combinations(range(n), 2) if adj[u] >> v & 1]
    assert not sp_reducible(n, E)                  # G itself has a K4 minor
    for v in range(n):
        assert sp_reducible(set(range(n)) - {v}, [e for e in E if v not in e])
    if n <= CLIP_MAX:
        for v in range(n):
            sub = list(realize.induced(adj, ((1 << n) - 1) & ~(1 << v)))
            pts = realize.clip(len(sub), realize.relaxation_rows(sub))
            assert pts == realize.stable_indicators(sub)
        pts = realize.clip(n, realize.relaxation_rows(adj))
        assert tuple(int(xi * 3) for xi in x) + (3,) in pts
    log(f"F({a},{b}): n={n} g6 {to_graph6(adj)}  tight rows {len(tight)} = n, "
        f"w.x = {val} > alpha_w = {al}" + ("  [check_point]" if n <= CHECK_POINT_MAX else "")
        + ("  [clip: x vertex, all G-v h-perfect]" if n <= CLIP_MAX else ""))
    return adj, paths


def explicit_two_pairs(d, P=None, D=None, S=None):
    """sites for F(2d-1, 2d+3) with sums S, S+1 and differences d, D (see COVER.md 3)."""
    a, b = 2 * d - 1, 2 * d + 3
    adj, paths = family(a, b)
    n = len(adj)
    P = P if P is not None else 2 * d + 1
    D = D if D is not None else 4 * d + 3
    S = S if S is not None else 2 * P + 2 * D + 4 * d + 2
    site = {0: P, 1: P - d, 2: S - P, 3: S - P + d}
    A, B = paths
    x = P                                          # path A: R2 first, length 2d-1
    for i, v in enumerate(A[1:-1], start=1):
        x = (S + 1 - x) if i % 2 else (S - x)
        site[v] = x
    assert (S + 1 - x if (len(A) - 1) % 2 else S - x) == site[3]
    y = P - d + D                                  # path B: +D, then R1 first (2d+1 steps), then +D
    site[B[1]] = y
    for i, v in enumerate(B[2:-1], start=1):
        y = (S - y) if i % 2 else (S + 1 - y)
        site[v] = y
    assert y + D == site[2]
    sites = [site[v] for v in range(n)]
    realize.verify(adj, sites, [S, S + 1], [d, D])
    return a, b, sites, (S, S + 1), (d, D)


def main():
    out = []

    def log(s=""):
        print(s, flush=True)
        out.append(s)

    t0 = time.time()
    log("# COVER: realised minimal non-h-perfect graphs of unbounded size")
    log()
    log("## (H) + (M): every F(a,b) with a <= b odd, a,b >= 3, n = a+b+2 <= %d" % NMAX)
    count = 0
    for n in range(8, NMAX + 1, 2):
        for a in range(3, n - 4, 2):
            b = n - 2 - a
            if b < a:
                break
            check_member(a, b, log)
            count += 1
    log(f"{count} members checked, at least one on every even n from 8 to {NMAX}")
    print(f"[stderr] (H)+(M) {time.time() - t0:.0f} s", file=sys.stderr)
    log()
    log("## (R1) explicit two-pair realisation of F(2d-1, 2d+3), d = 2..%d" % DMAX)
    for d in range(2, DMAX + 1):
        a, b, sites, sums, diffs = explicit_two_pairs(d)
        if d <= 4 or d == DMAX:
            log(f"d={d}: F({a},{b}) n={len(sites)} sums {list(sums)} differences {list(diffs)} sites {sites}")
    log(f"all {DMAX - 1} explicit witnesses verified by realize.verify")
    log()
    log("## (R2) realize.search witnesses (edge subsets), mode (a) three lengths for n <= %d, mode (b) two pairs for n <= %d" % (SEARCH_MAX_A, SEARCH_MAX))
    for n in range(8, SEARCH_MAX + 1, 2):
        for a in range(3, n - 4, 2):
            b = n - 2 - a
            if b < a:
                break
            adj, _ = family(a, b)
            for key in ("a", "b"):
                if key == "a" and n > SEARCH_MAX_A:
                    continue
                log(f"F({a},{b}) " + realize.realize_one(adj, key))
    print(f"[stderr] (R) {time.time() - t0:.0f} s", file=sys.stderr)
    log()
    log("## (C) consistency with realize.py on the n <= 8 census")
    minimal, _ = realize.census_minimal(lambda s: None)
    assert len(minimal) == 26
    names = {canon(m["adj"]) if isinstance(m, dict) else canon(m): i + 1 for i, m in enumerate(minimal)}
    f33 = canon(family(3, 3)[0])
    assert f33 in names
    log(f"census_minimal: 26 graphs; F(3,3) = M{names[f33]}")
    odd_k4 = []
    for n in range(4, 9):
        for g in all_graphs(n):
            if is_tf_odd_k4(g):
                odd_k4.append(canon(g))
    assert f33 in odd_k4
    for c in odd_k4:
        tag = f"M{names[c]} (minimal non-h-perfect)" if c in names else "not in M1-M26 (h-perfect or not minimal)"
        log(f"triangle-free K4 subdivision with four odd faces on <= 8 vertices: g6 {to_graph6(list(c))} -> {tag}")
    log()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


def is_tf_odd_k4(adj):
    n = len(adj)
    deg = [popcount(m) for m in adj]
    if sorted(deg)[-4:] != [3, 3, 3, 3] or any(d not in (2, 3) for d in deg) or sum(deg) != 2 * (n + 2):
        return False
    if any(adj[u] & adj[v] for u, v in combinations(range(n), 2) if adj[u] >> v & 1):
        return False
    br = [v for v in range(n) if deg[v] == 3]
    length = {}
    for s in br:                                   # walk each branch path
        for t in range(n):
            if not adj[s] >> t & 1:
                continue
            prev, cur, L = s, t, 1
            while deg[cur] == 2:
                nxt = [u for u in range(n) if adj[cur] >> u & 1 and u != prev][0]
                prev, cur, L = cur, nxt, L + 1
            if cur == s:
                return False
            key = frozenset((s, cur))
            if key in length and length[key] != L:
                return False                       # parallel paths: not a K4 subdivision
            length[key] = L
    if len(length) != 6:
        return False
    return all((length[frozenset((p, q))] + length[frozenset((q, r))] + length[frozenset((p, r))]) % 2
               for p, q, r in combinations(br, 3))


if __name__ == "__main__":
    main()
