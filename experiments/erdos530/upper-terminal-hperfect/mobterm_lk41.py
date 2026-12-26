"""MOBTERM_LK41 (Erdős #530, BOUND P9ce, t-3eeaed8d28): which single put-backs into F - T are h-perfect?
F is the L = 10 final graph (MOBTERM_LK20/LK24), T = mobterm_lk32.T (66 sites), F - T h-perfect (MOBTERM_LK32).

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged) and checked against its counts 2403/3077.
  2. [exact computation] For every site v in mobterm_lk41_atoms.json the script checks, in integer arithmetic:
     a. S contains v and lies in F - (T - v);
     b. the stored point x = X/d lies in HSTAB(F[S]): x >= 0, every maximal clique row, and every odd-cycle row.
        With l(uv) = 1 - x_u - x_v >= 0, an odd cycle C has x(C) <= (|C|-1)/2 iff l(C) >= 1; the least length
        of an odd closed walk is computed from every vertex of an odd cycle transversal (Dijkstra, integers);
     c. alpha_w(F[S]) by enumerating the stable subsets of the transversal and, for each one, a maximum-weight
        stable set of the remaining bipartite graph by König's theorem (weight minus an integer maximum flow);
     d. w.x > alpha_w.  So F[S] is not h-perfect, and neither is F - (T - v);
     e. S lies in LK36's large piece of v (MOBTERM_LK41.md section 1), so that piece is not h-perfect either:
        F[S] has no clique cutset and shares two non-adjacent vertices with LK36's odd K4 in the piece, or
        (where this test does not apply) the piece is recomputed with mobterm_lk36.atoms_through, unchanged.
  3. [exact computation] The finite facts behind the proof (MOBTERM_LK41.md section 2) that F - (T - 20909) is
     h-perfect, so tau_nhp(F) <= 65: the 2-vertex cut {22628, 23774}, the 9-vertex side A, h-perfection of A with
     a u-v path of length 2 or 3 added (mobterm_lk30.hperfect_exact, unchanged), and all odd holes of these graphs.
  4. [exact computation] The 39-vertex piece of v = -24513 is bipartite plus two edges (structure only; its
     h-perfection stays [open]).
The atoms were found by search code outside this check (random search, HiGHS LPs and a SAT solver).  No solver is used here.
Imports are unchanged.  Run: python3 -IB mobterm_lk41.py > mobterm_lk41.log (timing on stderr).
"""
import json
import resource
import sys
import time
from collections import defaultdict, deque
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations
from multiprocessing import get_context
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk36 as lk36     # noqa: E402
import mobterm_lk30 as lk30     # noqa: E402
import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled (no -O)")

T = set(lk36.T)
SMALL = {11932, 13642, 14024, 14606}        # not h-perfect by MOBTERM_LK36, section 2
V39 = -24513
VH = 20909                                  # F - (T - VH) is h-perfect


def induced(S, nb):
    return {u: nb[u] & S for u in S}


def colouring(a, X):
    """A 2-colouring of a - X, or None."""
    col = {}
    for s in sorted(a):
        if s in X or s in col:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for z in a[u]:
                if z in X:
                    continue
                if z not in col:
                    col[z] = 1 - col[u]
                    q.append(z)
                elif col[z] == col[u]:
                    return None
    return col


def odd_cycle(a, X):
    """Vertices of a closed odd walk of a - X (tree paths plus one edge), or None."""
    col, par = {}, {}
    for s in sorted(a):
        if s in X or s in col:
            continue
        col[s], par[s] = 0, None
        q = deque([s])
        while q:
            u = q.popleft()
            for z in sorted(a[u]):
                if z in X:
                    continue
                if z not in col:
                    col[z], par[z] = 1 - col[u], u
                    q.append(z)
                elif col[z] == col[u]:
                    A, B = [u], [z]
                    for P in (A, B):
                        while par[P[-1]] is not None:
                            P.append(par[P[-1]])
                    while len(A) > 1 and len(B) > 1 and A[-2] == B[-2]:
                        A.pop()
                        B.pop()
                    return sorted(set(A) | set(B))
    return None


def transversal(a):
    """An odd cycle transversal (iterative deepening over vertices of degree >= 3 on an odd cycle); checked."""
    def rec(X, k):
        C = odd_cycle(a, X)
        if C is None:
            return X
        if k == 0:
            return None
        for c in [c for c in C if len(a[c]) > 2] or C:
            r = rec(X | {c}, k - 1)
            if r is not None:
                return r
        return None
    k = 0
    while True:
        r = rec(frozenset(), k)
        if r is not None:
            assert colouring(a, r) is not None
            return sorted(r)
        k += 1


def maximal_cliques(a):
    out = []

    def bk(R, P, Q):
        if not P and not Q:
            out.append(sorted(R))
        for z in sorted(P):
            bk(R | {z}, P & a[z], Q & a[z])
            P = P - {z}
            Q = Q | {z}
    bk(set(), set(a), set())
    return out


def in_hstab(a, X, d, oct_):
    """X/d satisfies x >= 0, all clique rows and all odd-cycle rows of the graph a (integers only)."""
    if any(c < 0 for c in X.values()) or any(sum(X[u] for u in K) > d for K in maximal_cliques(a)):
        return False
    for s in oct_:                          # every odd cycle meets oct_
        dist, h = {(s, 0): 0}, [(0, s, 0)]
        while h:
            c, u, p = heappop(h)
            if c > dist[u, p]:
                continue
            for z in a[u]:
                q = c + d - X[u] - X[z]
                if q < dist.get((z, 1 - p), q + 1):
                    dist[z, 1 - p] = q
                    heappush(h, (q, z, 1 - p))
        if dist.get((s, 1), d) < d:
            return False
    return True


def bipartite_alpha(a, col, w):
    """Maximum weight of a stable set of the bipartite graph a: w(V) - max flow (König), integers, Dinic."""
    s, t = "s", "t"
    cap = defaultdict(dict)
    big = sum(w[u] for u in a) + 1
    for u in a:
        x, y = (s, u) if col[u] == 0 else (u, t)
        cap[x][y], cap[y][x] = w[u], 0
        if col[u] == 0:
            for z in a[u]:
                cap[u][z], cap[z][u] = big, 0
    flow = 0
    while True:
        lev, q = {s: 0}, deque([s])
        while q:
            u = q.popleft()
            for z, c in cap[u].items():
                if c > 0 and z not in lev:
                    lev[z] = lev[u] + 1
                    q.append(z)
        if t not in lev:
            break
        it = {u: iter(list(cap[u])) for u in cap}
        path = [s]
        while path:
            u = path[-1]
            if u == t:
                f = min(cap[x][y] for x, y in zip(path, path[1:]))
                for x, y in zip(path, path[1:]):
                    cap[x][y] -= f
                    cap[y][x] += f
                flow += f
                path = [s]
                it = {u: iter(list(cap[u])) for u in cap}
                continue
            for z in it[u]:
                if cap[u][z] > 0 and lev.get(z) == lev[u] + 1:
                    path.append(z)
                    break
            else:
                lev[u] = -1
                path.pop()
    # lev is now the source side of a minimum cut; J is a stable set whose weight equals the upper bound w(V) - flow
    J = {u for u in a if (u in lev) == (col[u] == 0)}
    assert all(not (a[u] & J) for u in J) and sum(w[u] for u in J) == sum(w[u] for u in a) - flow
    return sum(w[u] for u in a) - flow


def alpha(a, w, oct_):
    best = 0

    def rec(i, I):
        nonlocal best
        if i == len(oct_):
            gone = set(oct_) | {z for u in I for z in a[u]}
            b = induced(set(a) - gone, a)
            best = max(best, sum(w[u] for u in I) + bipartite_alpha(b, colouring(b, ()), w))
            return
        rec(i + 1, I)
        if not a[oct_[i]] & set(I):
            rec(i + 1, I + [oct_[i]])
    rec(0, [])
    return best


def check_atom(v, rec, U, nb):
    S = set(rec["S"])
    assert len(S) == len(rec["S"]) == len(rec["w"]) == len(rec["X"])
    assert v in T and v in S and S <= U and not S & (T - {v})
    a, d = induced(S, nb), rec["d"]
    w, X = dict(zip(rec["S"], rec["w"])), dict(zip(rec["S"], rec["X"]))
    assert d > 0 and all(isinstance(c, int) and c >= 0 for c in w.values())
    O = transversal(a)
    assert in_hstab(a, X, d, O), v
    al = alpha(a, w, O)
    wx = Fraction(sum(w[u] * X[u] for u in S), d)
    assert wx > al, v
    return len(S), sum(map(len, a.values())) // 2, len(O), wx, al


def no_clique_cutset(a):
    """a - K is connected for K empty and for every clique K of a with 1, 2 or 3 vertices; a has no K4."""
    edges = [(x, y) for x in a for y in a[x] if x < y]
    tri = [(x, y, z) for x, y in edges for z in a[x] & a[y] if z > y]
    assert all(not a[x] & a[y] & a[z] for x, y, z in tri)
    for K in [()] + [(x,) for x in a] + edges + tri:
        s = next(u for u in a if u not in K)
        seen, st = set(K) | {s}, [s]
        while st:
            for z in a[st.pop()]:
                if z not in seen:
                    seen.add(z)
                    st.append(z)
        if len(seen) != len(a):
            return False
    return True


def linked(S, W, nb):
    """S and LK36's K4 vertices W share two non-adjacent vertices, and F[S] has no clique cutset."""
    C = sorted(S & W)
    return any(y not in nb[x] for x, y in combinations(C, 2)) and no_clique_cutset(induced(S, nb))


def large_piece(v):
    """Vertex set of LK36's large piece of v, recomputed (lk36.G is set in main and inherited by the workers)."""
    big = [V for V in (set(lk36.lk24.adj_of(P)) for P in lk36.atoms_through(v)) if len(V) >= 100]
    assert len(big) == 1
    return big[0]


def brute_alpha(a, w):
    V = sorted(a)
    best = 0
    for m in range(1 << len(V)):
        J = {V[i] for i in range(len(V)) if m >> i & 1}
        if all(not a[u] & J for u in J):
            best = max(best, sum(w[u] for u in J))
    return best


def odd_holes(a):
    """All odd holes (induced cycles of odd length >= 5) of a small graph, by enumeration."""
    out = []
    for k in range(5, len(a) + 1, 2):
        for S in combinations(sorted(a), k):
            b = induced(set(S), a)
            if all(len(b[u]) == 2 for u in S):
                seen, st = {S[0]}, [S[0]]
                while st:
                    for z in b[st.pop()] - seen:
                        seen.add(z)
                        st.append(z)
                if len(seen) == k:
                    out.append(S)
    return out


def check_20909(U, nb):
    """The finite facts used in MOBTERM_LK41.md section 2."""
    u, v, b, c = 22628, 23774, 22055, 20336
    core = {20336, 20527, 20718, 20909, 21482, 21673, 22055}
    G = U - (T - {VH})
    assert core | {u, v} <= G and v not in nb[u]
    assert set().union(*(nb[x] & G for x in core)) - core == {u, v}          # {u, v} separates core from the rest
    assert b in core and c in core and not {b, c} & T
    assert nb[b] & G - core == {u} and nb[VH] & G - core == {u} and nb[c] & G - core == {v}
    assert c in nb[b] and c in nb[VH]                                       # u-b-c-v and u-VH-c-v are paths
    A = induced(core | {u, v}, nb)
    EA = [(x, y) for x in A for y in A[x] if x < y]
    res = {}
    for name, path in (("P2", (u, 1, v)), ("P3", (u, 1, 2, v))):
        E = EA + list(zip(path, path[1:]))
        ok, cnt = lk30.hperfect_exact(E)
        assert ok
        res[name] = (cnt, odd_holes({x: set(y) for x, y in lk36.lk24.adj_of(E).items()}))
    assert res["P3"][1] == []
    assert sorted(map(sorted, res["P2"][1])) == [sorted((1, u, v, c, VH)), sorted((1, u, v, c, b))]
    print(f"3. v = {VH}: h-perfect.  {{{u}, {v}}} (non-adjacent) separates the 7 sites {sorted(core)}")
    print(f"   from the other {len(G) - 9} sites; A = these 9 sites, {len(EA)} edges.  A + P3 (path u-1-2-v): h-perfect,")
    print(f"   {res['P3'][0]} stable sets, no odd hole.  A + P2 (path u-1-v): h-perfect, {res['P2'][0]} stable sets, odd holes")
    print(f"   {res['P2'][1]}.  With MOBTERM_LK41.md section 2: tau_nhp(F) <= {len(T) - 1}")


def controls():
    def graph(E):
        a = defaultdict(set)
        for x, y in E:
            a[x].add(y)
            a[y].add(x)
        return dict(a)
    C5 = [(i, (i + 1) % 5) for i in range(5)]
    W5 = graph(C5 + [(5, i) for i in range(5)])
    O = transversal(W5)
    w = {i: 1 for i in range(5)} | {5: 2}
    assert len(O) == 2 and alpha(W5, w, O) == brute_alpha(W5, w) == 2
    third = {i: 1 for i in range(6)}
    assert in_hstab(W5, third, 3, O)                             # 7/3 > 2: W5 is not h-perfect
    half = graph(C5)
    assert not in_hstab(half, {i: 1 for i in range(5)}, 2, transversal(half))    # 5/2 > 2 violates the odd hole
    assert in_hstab(half, {i: 2 for i in range(5)}, 5, transversal(half))
    seed, n = 12345, 9
    for _ in range(60):                                          # alpha against brute force
        E = []
        for i in range(n):
            for j in range(i):
                seed = (seed * 1103515245 + 12345) % 2**31
                if seed >> 16 & 3 == 0:
                    E.append((i, j))
        a = graph(E)
        w = {}
        for u in sorted(a):
            seed = (seed * 1103515245 + 12345) % 2**31
            w[u] = (seed >> 16) % 5
        assert alpha(a, w, transversal(a)) == brute_alpha(a, w)
    assert no_clique_cutset(W5) and not no_clique_cutset(graph([(0, 1), (1, 2), (2, 0), (1, 3), (2, 3)]))
    print("controls: W5 rejected as h-perfect (7/3 > 2); C5 row enforced; alpha_w = brute force on 60 small graphs")


def main():
    t0 = time.time()
    controls()
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077 and len(T) == 66 and T <= U
    nb = defaultdict(set)
    for e in Efin:
        x, y = tuple(e)
        nb[x].add(y)
        nb[y].add(x)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}; |T| = {len(T)}")
    print(f"   [{time.time() - t0:.0f} s] rebuilt F", file=sys.stderr, flush=True)

    data = {int(v): r for v, r in json.loads((HERE / "mobterm_lk41_atoms.json").read_text()).items()}
    large = sorted(T - SMALL)
    assert len(large) == 62 and set(data) <= set(large) - {V39, VH}
    print("1. sites v with an atom F[S], v in S, inside F - (T - v), and w.x > alpha_w for an exact x in HSTAB(F[S])")
    for v in sorted(data):
        n, m, o, wx, al = check_atom(v, data[v], U, nb)
        print(f"   v = {v}: NOT h-perfect; |S| = {n}, {m} edges, odd cycle transversal {o}, w.x = {wx} > alpha_w = {al}")
    k4 = {int(v): {x for p in q for x in p}
          for v, q in json.loads((HERE / "mobterm_lk36_k4.json").read_text()).items()}
    lk36.G.update(U=U, nb=nb)
    rest = [v for v in sorted(data) if not linked(set(data[v]["S"]), k4[v], nb)]
    with get_context("fork").Pool(4) as pool:
        big = pool.map(large_piece, rest, chunksize=1)
    assert all(set(data[v]["S"]) <= V for v, V in zip(rest, big))
    print(f"   every S lies in LK36's large piece of v: {len(data) - len(rest)} by two non-adjacent vertices shared with")
    print(f"   LK36's odd K4 and no clique cutset of F[S]; {len(rest)} by recomputing the piece: "
          + ", ".join(f"{v} ({len(V)} vertices)" for v, V in zip(rest, big)))
    left = [v for v in large if v not in data and v not in (V39, VH)]
    print(f"2. decided (not h-perfect): {len(data)} of the 61 sites other than {V39}; neither here nor in 3: {left}")
    assert not left
    check_20909(U, nb)

    P = max(lk36.atoms_through(V39), key=len)
    a = lk36.lk24.adj_of(P)
    V = sorted(a)
    ix = {u: i for i, u in enumerate(V)}
    same = sorted((ix[x], ix[y]) for x in V for y in a[x] if x < y and (ix[x] - ix[y]) % 2 == 0)
    assert len(V) == 39 and len(P) == 64 and same == [(19, 21), (28, 30)]
    assert V[28] in a[V[19]] and V[30] in a[V[21]]
    ends = [V[i] for i in (19, 21, 28, 30)]
    for i, j in ((19, 28), (19, 30), (21, 28), (21, 30)):
        assert colouring(a, {V[i], V[j]}) is not None
    print(f"4. v = {V39}: P has 39 vertices, 64 edges; sorted, all edges but two join indices of opposite parity;")
    print(f"   the two are {ends[0]}~{ends[1]} and {ends[2]}~{ends[3]}, and one end of each hits every odd cycle")
    print(f"SUMMARY: of the 62 large-piece sites {len(data)} are not h-perfect, 1 is h-perfect ({VH}), "
          f"1 is undecided ({V39})")
    rss = [resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN)]
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss[0]} KiB (largest worker {rss[1]} KiB)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
