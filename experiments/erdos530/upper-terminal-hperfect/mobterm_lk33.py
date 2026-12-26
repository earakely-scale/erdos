"""P9bt (Erdős #530): a 19-site deletion certificate for LK7's L=11 host.

Rebuild H, split H-T at one edge clique and check explicit two-colourings
after one apex per piece. Also account for every block separately.
Run python3 -IB mobterm_lk33.py from this directory.
"""
import resource
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import mobterm_lk7 as lk7
import mobterm_lk9 as lk9
import mobterm_lk11 as lk11
import mobterm_lk24 as lk24

# Move four sites of LK11's transversal onto column 5, then restore three apices.
MOVES = {12687: 12696, 14406: 14415, 26457: 26448, 28185: 28167}
APICES = {10977, 17662, 20718}
K = {18999, 19381}


def main():
    start = time.monotonic()
    _, idx, _, place, _, X, E, S, nb = lk7.build()
    old = set(lk11.T_H)
    assert MOVES.keys() <= old and not old.intersection(MOVES.values())
    shifted = (old - MOVES.keys()) | set(MOVES.values())
    assert APICES <= shifted <= X and len(shifted) == 22
    assert {place[idx(r, 5)] for r in range(11)} - shifted == {place[idx(5, 5)]}
    T = shifted - APICES
    assert len(T) == 19
    V = X - T
    edges = {tuple(sorted(e)) for e in list(E) + S if T.isdisjoint(e)}
    assert len(edges) == 2666
    print(f"LK7 H: {len(X)} sites, {len(E)} base edges, {len(S)} S edges")
    print(f"T ({len(T)} sites) = {sorted(T)}")
    print(f"H-T: {len(V)} sites, {len(edges)} edges")

    # Every edge must be covered, including the common edge K.
    assert K <= V and tuple(sorted(K)) in edges
    graph = {u: nb[u] & V for u in V}
    components = lk24.components(graph, K)
    assert len(components) == 5
    print(f"Cut at edge {sorted(K)}. Each piece includes both endpoints.")
    covered = set()
    pieces = {}
    for C in sorted(components, key=len, reverse=True):
        P = C | K
        inside = {(u, w) for u, w in edges if u in P and w in P}
        ap = P & APICES
        assert len(ap) <= 1
        if ap:
            assert lk11.two_colour(P, graph) is None
        col = lk11.two_colour(P - ap, graph)
        assert col is not None and set(col) == P - ap and set(col.values()) <= {0, 1}
        assert all(u in ap or w in ap or col[u] != col[w] for u, w in inside)
        covered.update(inside)
        apex = next(iter(ap), None)
        if ap:
            pieces[apex] = P
        print(f"  {len(P)} sites, {len(inside)} edges, apex {apex}, two-colouring checked")
    assert pieces.keys() == APICES and covered == edges
    assert set.union(*components) == V - K and sum(map(len, components)) == len(V) - 2

    # The two nonbipartite blocks inherit the colourings above. Only
    # the smaller one needs the clique split, restricted to that block.
    blocks = lk9.blocks(V, graph)
    assert Counter(tuple(sorted(e)) for B in blocks for e in B) == Counter(edges)
    counts = Counter()
    for B in blocks:
        U = {u for e in B for u in e}
        if lk9.bipartite(B):
            kind = "bipartite"
        elif U <= pieces[10977]:
            kind = "apex 10977"
        else:
            assert K <= U <= pieces[17662] | pieces[20718]
            assert {17662, 20718} <= U
            kind = "split at K, apices 17662 and 20718"
        counts[len(U), len(B), kind] += 1
    print(f"Blocks ({len(blocks)} total), grouped by (sites, edges):")
    for (n, m, kind), count in sorted(counts.items()):
        print(f"  {count} x ({n}, {m}): {kind}")
    print("tau_nhp(H) <= 19 [exact computation + paper proof]")
    print("ALL CHECKS PASSED")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{time.monotonic() - start:.2f} s, peak RSS {rss} KiB", file=sys.stderr)


if __name__ == "__main__":
    main()
