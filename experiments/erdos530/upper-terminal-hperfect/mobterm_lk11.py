"""MOBTERM_LK11 (Erdős #530, BOUND P9av, t-b2210eb4bd): smaller upper bounds on nu_nhp(H) and tau_nhp(H) for the
L=11 host H = G[X] + S of MOBTERM_LK6/LK7/LK9 (X = ep2.embed_mobius(11,11,9,5,5,30,5), S = mobterm_lk6_S_L11.txt).

  1. [paper proof] Bipartite graphs are perfect, hence h-perfect.  So every non-h-perfect induced subgraph H[W]
     contains an odd cycle, and any vertex set T with H - T bipartite (an odd cycle transversal) meets every
     witness.  Hence nu_nhp(H) <= |T| and tau_nhp(H) <= |T|.
  2. [exact computation] The hard-coded sets below were found by a MILP on the graph with its degree-2 paths
     contracted (search script not part of this check; MILP time-limited, so no optimality is claimed).  This
     script rebuilds H with mobterm_lk7.build(), checks the 2-colouring of H - T_H by BFS, and checks the LK9
     block structure (H is one 2-connected block, so LK9's T' has to break all of it).
Imports (ep2, ep3, census, mobterm_lk4, mobterm_tau6, mobterm_lk7, mobterm_lk9) are unchanged.
Run: python3 -IB mobterm_lk11.py > mobterm_lk11.log (timing on stderr).
"""
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

import mobterm_lk7 as lk7   # noqa: E402
import mobterm_lk9 as lk9   # noqa: E402

assert __debug__, "run without -O"

# odd cycle transversal of G[X] (the band cut), 11 vertices
T_G = [16089, 17817, 17826, 19554, 19572, 21282, 21300, 21327, 23028, 23037, 23055]
# odd cycle transversal of H = G[X] + S, 22 vertices
T_H = [10977, 12687, 14406, 16134, 17662, 17853, 18426, 18617, 19190, 19372, 19390, 19563, 19581, 19763, 19954,
       20527, 20718, 21291, 23010, 24729, 26457, 28185]


def two_colour(V, adj):
    """BFS 2-colouring of the graph adj restricted to V; returns the colouring or None if V spans an odd cycle."""
    col = {}
    for s in sorted(V):
        if s in col:
            continue
        col[s] = 0
        st = [s]
        while st:
            u = st.pop()
            for v in adj[u]:
                if v not in V:
                    continue
                if v not in col:
                    col[v] = 1 - col[u]
                    st.append(v)
                elif col[v] == col[u]:
                    return None
    return col


def main():
    t0 = time.time()
    adjH, idx, closure, place, paths, X, E, S, nb = lk7.build()
    Sset = {frozenset(p) for p in S}
    Eg = {frozenset(e) for e in E}
    adjG = {v: {u for u in nb[v] if frozenset((u, v)) in Eg} for v in X}
    assert all(frozenset((u, v)) in Eg or frozenset((u, v)) in Sset for v in X for u in nb[v])
    print(f"H = G[X] + S: |X| = {len(X)}, |E(G[X])| = {len(E)}, |S| = {len(S)}")
    print(f"   [{time.time() - t0:.0f} s build]", file=sys.stderr)

    blk = lk9.blocks(X, nb)
    big = [B for B in blk if len(B) > 1]
    nv = len({v for e in big[0] for v in e})
    print(f"1. blocks of H: {len(blk)}; the only block has {nv} vertices and {len(big[0])} edges, "
          f"contains all {sum(frozenset(e) in Sset for e in big[0])} S edges, bipartite: {lk9.bipartite(big[0])}")
    assert len(blk) == 1 and nv == len(X) and len(big[0]) == len(E) + len(S)
    assert two_colour(set(X), adjG) is None and two_colour(set(X), nb) is None

    TG, TH = set(T_G), set(T_H)
    assert len(TG) == len(T_G) and TG <= set(X) and len(TH) == len(T_H) and TH <= set(X)
    assert two_colour(set(X) - TG, adjG) is not None
    assert two_colour(set(X) - TH, nb) is not None
    print(f"2. G[X] - T_G is bipartite for |T_G| = {len(TG)} (checked): T_G = {sorted(TG)}")
    print(f"   H - T_H is bipartite for |T_H| = {len(TH)} (checked): T_H = {sorted(TH)}")
    print(f"   T_H touches {len(TH & {v for p in S for v in p})} S vertices, |T_H & T_G| = {len(TH & TG)}")
    ub = len(TH)
    print(f"   => nu_nhp(H) <= {ub} and tau_nhp(H) <= {ub}   [paper proof + exact computation]")
    print(f"SUMMARY: 2 <= nu_nhp(H) <= {ub};  6 <= tau_nhp(H) <= {len(TH)}   (lower bounds from MOBTERM_LK9)")
    print("ALL CHECKS PASSED")
    print(f"time {time.time() - t0:.1f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
