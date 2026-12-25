"""MOBTERM_LK29 (Erdős #530, BOUND P9bo, t-fc817e8dd0): tau_nhp(H) <= 21 for the L = 11 host H = G[X] ∪ S
(mobterm_lk7.build(), X = ep2.embed_mobius(11,11,9,5,5,30,5), 187 S edges); LK11 had <= 22.

  1. H is rebuilt by mobterm_lk7.build() (unchanged).
  2. [exact computation] T is hard-coded: LK11's 22-vertex odd cycle transversal T_H minus the site 19390.
     Every block (mobterm_lk9.blocks, unchanged) of H - T is certified by MOBTERM_LK24's routine
     (mobterm_lk24.certify / mobterm_lk24.split, unchanged): clique, bipartite (BFS 2-colouring),
     series-parallel, or almost bipartite (explicit v with piece - v 2-colourable), splitting along edge/triangle
     clique cutsets if needed.  No solver is in the check path.  The script also re-finds the apex explicitly.
  3. [paper proof] As in MOBTERM_LK24 §1: bipartite graphs and cliques are perfect, series-parallel graphs
     (Boulala-Uhry 1979) and almost bipartite graphs (Fonlupt-Uhry 1982) are t-perfect, t-perfect graphs are
     h-perfect, and clique-sums of h-perfect graphs are h-perfect (Chvatal 1975).  So H - T is h-perfect and
     tau_nhp(H) <= |T| = 21.
Imports (mobterm_lk7, mobterm_lk9, mobterm_lk11, mobterm_lk24 and their helpers) are unchanged.
Run: python3 -IB mobterm_lk29.py > mobterm_lk29.log (timing on stderr).
"""
import resource
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7     # noqa: E402
import mobterm_lk9 as lk9     # noqa: E402
import mobterm_lk11 as lk11   # noqa: E402
import mobterm_lk24 as lk24   # noqa: E402

assert __debug__, "run without -O"

T = [10977, 12687, 14406, 16134, 17662, 17853, 18426, 18617, 19190, 19372, 19563, 19581, 19763, 19954, 20527,
     20718, 21291, 23010, 24729, 26457, 28185]


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    X = set(X)
    print(f"H (mobterm_lk7.build, L = 11): |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)}")
    TT = set(T)
    assert len(TT) == len(T) == 21 and TT <= X
    assert TT < set(lk11.T_H) and set(lk11.T_H) - TT == {19390}
    print(f"1. T = T_H(LK11) - {{19390}}, |T| = {len(TT)}")

    kinds, cuts, nblocks, big = Counter(), Counter(), 0, Counter()
    for B in lk9.blocks(X - TT, nb):
        nblocks += 1
        st = [[tuple(e) for e in B]]
        while st:
            P = st.pop()
            k = lk24.certify(P)
            if k is not None:
                kinds[k] += 1
                nv = len({v for e in P for v in e})
                if nv >= 20:
                    big[(k, nv)] += 1
                continue
            s = lk24.split(P)
            assert s is not None, "uncertified piece"
            cuts[len(s[0])] += 1
            st.extend(s[1])
    print(f"2. H - T has {nblocks} blocks; clique cutsets used: {sorted(cuts.items())} (size: count)")
    print(f"   certified pieces: {sorted(kinds.items())}")
    print(f"   pieces with >= 20 vertices (class, vertices): {sorted(big.items())}")

    # explicit apex: H - T - 19390 is bipartite (it is H - T_H), H - T is not
    a = lk24.adj_of([tuple(e) for B in lk9.blocks(X - TT, nb) for e in B])
    assert not lk24.two_colourable(a) and lk24.two_colourable(a, skip=19390)
    print("   H - T is not bipartite; H - T - 19390 is bipartite (19390 is an apex)")
    print(f"   => H - T is h-perfect and tau_nhp(H) <= {len(TT)}   [exact computation + paper proof]")
    print(f"SUMMARY: 7 <= tau_nhp(H) <= {len(TT)}  (MOBTERM_LK25 lower bound; LK11 upper bound was {len(lk11.T_H)})")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
