"""MOBTERM_LK24 (Erdős #530, BOUND P9bi, t-fc25bc161e): a smaller transversal T with F - T h-perfect, for the
L = 10 final graph F on U∩X of MOBTERM_LK16/LK20 (X = ep2.embed_mobius(11,11,9,5,5,30,5)).

  1. F is rebuilt by mobterm_lk16.replay_full (unchanged), as in MOBTERM_LK20, and checked against its counts.
  2. [exact computation] T is hard-coded.  Every block (mobterm_lk9.blocks, unchanged) of F - T is split
     recursively along clique cutsets K (an edge or a triangle of the piece whose removal disconnects it) into
     induced pieces P[C ∪ K], until every piece is certified as one of
        edge / bipartite  (explicit BFS 2-colouring),
        clique            (all pairs adjacent),
        series-parallel   (deleting vertices of degree <= 2, joining the two neighbours of a degree-2 vertex,
                           empties the piece: no K4 minor),
        almost bipartite  (an explicit vertex v with piece - v 2-colourable).
     No solver is used; the pieces are found and checked by the code below.
  3. [paper proof] Edges, bipartite graphs and cliques are perfect; series-parallel graphs are t-perfect
     (Boulala-Uhry 1979); almost bipartite graphs are t-perfect (Fonlupt-Uhry 1982); t-perfect graphs are
     h-perfect.  Clique-sums of h-perfect graphs are h-perfect (Chvatal 1975: STAB of a clique-sum is the
     intersection of the pieces' STABs, and the pieces' clique/odd-cycle rows are rows of the whole graph).
     So F - T is h-perfect and tau_nhp(F) <= |T|.
The set T was found by greedy search code that is not part of this check (MOBTERM_LK24.md section 3).
Imports (mobterm_lk16, mobterm_lk8, mobterm_lk9 and their helpers) are unchanged.
Run: python3 -IB mobterm_lk24.py > mobterm_lk24.log (timing on stderr).
"""
import resource
import sys
import time
from collections import Counter, defaultdict, deque
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk16 as lk16     # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402
import mobterm_lk9 as lk9       # noqa: E402
import mobterm_lk20 as lk20     # noqa: E402

assert __debug__, "run without -O"

T = [-24513, -24079, -23119, -21988, -21295, -20924, -19704, -19567, -19351, -19338, 12505, 12687, 12705, 13078, 13278, 13442, 13642, 13660, 13669, 13824, 14024, 14042, 14242, 14397, 14606, 14615, 14779, 14788, 14806, 14815, 15006, 15161, 15388, 15570, 15734, 15934, 15961, 16307, 16534, 16689, 16725, 16880, 17298, 17453, 17644, 17871, 18217, 18408, 18444, 18635, 18790, 18981, 19208, 19363, 19590, 19772, 19963, 20136, 20536, 20709, 20909, 20918, 21282, 21300, 21482, 21864, 22246, 22437, 22819, 23127, 24846, 28087]


def adj_of(edges):
    a = defaultdict(set)
    for x, y in edges:
        a[x].add(y); a[y].add(x)
    return a


def two_colourable(a, skip=None):
    col = {}
    for s in sorted(a):
        if s == skip or s in col:
            continue
        col[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in a[u]:
                if v == skip:
                    continue
                if v not in col:
                    col[v] = 1 - col[u]; q.append(v)
                elif col[v] == col[u]:
                    return False
    return True


def series_parallel(a):
    adj = {v: set(s) for v, s in a.items()}
    st = sorted(adj)
    while st:
        v = st.pop()
        if v not in adj or len(adj[v]) > 2:
            continue
        ns = sorted(adj.pop(v))
        for u in ns:
            adj[u].discard(v)
        if len(ns) == 2:
            x, y = ns
            adj[x].add(y); adj[y].add(x)
        st.extend(ns)
    return not adj


def certify(edges):
    """Return the class of a piece (given by its edge list), or None."""
    a = adj_of(edges)
    n = len(a)
    if len(edges) == n * (n - 1) // 2:
        return "clique"
    if two_colourable(a):
        return "bipartite"
    if series_parallel(a):
        return "series-parallel"
    for v in sorted(a):
        if two_colourable(a, skip=v):
            return "almost bipartite"
    return None


def components(a, removed):
    seen, out = set(), []
    for s in sorted(a):
        if s in removed or s in seen:
            continue
        c, st = {s}, [s]
        seen.add(s)
        while st:
            u = st.pop()
            for v in a[u]:
                if v not in removed and v not in seen:
                    seen.add(v); c.add(v); st.append(v)
        out.append(c)
    return out


def split(edges):
    """A clique cutset K (edge or triangle) of the piece and the induced pieces P[C ∪ K], or None."""
    a = adj_of(edges)
    cands = sorted(tuple(sorted(e)) for e in edges)
    cands += [(x, y, z) for x in sorted(a) for y in sorted(a[x]) if y > x for z in sorted(a[x] & a[y]) if z > y]
    for K in cands:
        assert all(v in a[u] for u in K for v in K if u != v)        # K is a clique
        cs = components(a, set(K))
        if len(cs) > 1:
            return K, [[e for e in edges if set(e) <= c | set(K)] for c in cs]
    return None


def main():
    t0 = time.time()
    sites, D, E = lk8.core()
    events, U, Efin, info = lk16.replay_full(sites, E)
    U = set(U)
    assert len(U) == 2403 and len(Efin) == 3077
    nb = defaultdict(set)
    for e in Efin:
        a, b = tuple(e)
        nb[a].add(b); nb[b].add(a)
    print(f"F (mobterm_lk16.replay_full, L = 10): |U∩X| = {len(U)}, |E(F)| = {len(Efin)}")
    print(f"   [{time.time() - t0:.0f} s] rebuilt F", file=sys.stderr, flush=True)

    TT = set(T)
    assert len(TT) == len(T) and TT <= U
    kinds, cuts, nblocks, big = Counter(), Counter(), 0, Counter()
    for B in lk9.blocks(U - TT, nb):
        nblocks += 1
        st = [[tuple(e) for e in B]]
        while st:
            P = st.pop()
            k = certify(P)
            if k is not None:
                kinds[k] += 1
                nv = len({v for e in P for v in e})
                if nv >= 20:
                    big[(k, nv)] += 1
                continue
            s = split(P)
            assert s is not None, "uncertified piece"
            cuts[len(s[0])] += 1
            st.extend(s[1])
    print(f"2. |T| = {len(TT)}; F - T has {nblocks} blocks; clique cutsets used: "
          f"{sorted(cuts.items())} (size: count)")
    print(f"   certified pieces: {sorted(kinds.items())}")
    print(f"   pieces with >= 20 vertices (class, vertices): {sorted(big.items())}")
    print(f"   => F - T is h-perfect and tau_nhp(F) <= {len(TT)}   [exact computation + paper proof]")
    print(f"   T = {sorted(TT)}")
    print(f"   |T ∩ T_LK20| = {len(TT & set(lk20.T))}")
    print(f"SUMMARY: 8 <= tau_nhp(F) <= {len(TT)}  (MOBTERM_LK20: 8 <= tau_nhp(F) <= {len(lk20.T)})")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
