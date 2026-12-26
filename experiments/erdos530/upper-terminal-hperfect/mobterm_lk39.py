"""P9cc (Erdős #530): 18-site deletion certificates for the covers S138 and S138P.

Rebuild H', split H'-T at a listed vertex and a listed edge, and check an explicit
two-colouring of every piece after deleting at most one listed apex. No solver, no search.
Run python3 -IB mobterm_lk39.py from this directory.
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

import mobterm_lk11 as lk11
import mobterm_lk17 as lk17
import mobterm_lk24 as lk24

# cover: (T, apices, cutsets in the order they are used)
CERT = {
    "S138": ({12705, 14424, 16134, 17853, 18426, 18617, 19190, 19372, 19572, 19772, 19954, 20527, 20718, 21291, 23010,
              24729, 26448, 28176}, {10986, 17662, 21482}, [(14415,), (19381, 19763)]),
    "S138P": ({10968, 12687, 14415, 16134, 17853, 18426, 18617, 19190, 19572, 19754, 19772, 19954, 20527, 20718, 21291,
               23010, 24720, 26430}, {17662, 21482, 28158}, [(24729,), (19381, 19763)]),
}


def inside(P, edges):
    return {e for e in edges if e <= P}


def check(name, X, E, S, nb):
    T, A, cuts = CERT[name]
    X = set(X)
    assert T <= X and A <= X and not T & A and len(T) == 18
    all_edges = {frozenset(e) for e in E} | {frozenset(p) for p in S}
    assert len(all_edges) == len(E) + len(S) and all(len(e) == 2 and e <= X for e in all_edges)
    V = X - T
    edges = inside(V, all_edges)
    graph = {u: nb[u] & V for u in V}
    assert sum(map(len, graph.values())) == 2 * len(edges) and all(w in graph[u] for u, w in map(tuple, edges))
    print(f"T ({len(T)} sites) = {sorted(T)}")
    print(f"H'-T: {len(V)} sites, {len(edges)} edges; bipartite: {lk11.two_colour(V, graph) is not None}")

    pieces = [V]
    for cut in cuts:
        K = frozenset(cut)
        assert len(K) == 1 or (len(K) == 2 and K in edges)  # a vertex or an edge of H'-T
        home = [P for P in pieces if K <= P and A & P and len(A & P) > 1]
        assert len(home) == 1
        P = home[0]
        local = {u: graph[u] & P for u in P}
        comps = lk24.components(local, K)
        assert len(comps) > 1 and set().union(*comps) == P - K and sum(map(len, comps)) == len(P) - len(K)
        new = [C | K for C in comps]
        # no edge of P joins two components off K: every edge of P lies in a new piece
        assert set().union(*(inside(Q, edges) for Q in new)) == inside(P, edges)
        pieces.remove(P)
        pieces += new
        print(f"  cut at {sorted(K)}: {len(P)} sites -> {sorted(map(len, new), reverse=True)}")

    assert set().union(*pieces) == V and set().union(*(inside(P, edges) for P in pieces)) == edges
    small, used = Counter(), set()
    for P in sorted(pieces, key=lambda P: (-len(P), sorted(P))):
        ap, ins = P & A, inside(P, edges)
        assert len(ap) <= 1
        col = lk11.two_colour(P - ap, graph)
        assert col is not None and set(col) == P - ap and set(col.values()) <= {0, 1}
        assert all(e & ap or len({col[u] for u in e}) == 2 for e in ins)
        if ap:
            assert lk11.two_colour(P, graph) is None  # the apex is needed
            used |= ap
            print(f"  piece: {len(P)} sites, {len(ins)} edges, apex {min(ap)}, two-colouring checked")
        else:
            small[len(P), len(ins)] += 1
    for (n, m), c in sorted(small.items(), reverse=True):
        print(f"  {c} bipartite piece(s): {n} sites, {m} edges, two-colouring checked")
    assert used == A
    print(f"  pieces cover all {len(V)} sites and all {len(edges)} edges")
    print(f"  => tau_nhp(H') <= {len(T)}   [exact computation + paper proof]")


def main():
    start = time.monotonic()
    _, X, E = lk17.base()
    print(f"G[X]: {len(X)} sites, {len(E)} edges")
    assert [c[0] for c in lk17.COVERS] == list(CERT)
    for name, fn, sha in lk17.COVERS:
        S, nb = lk17.host(fn, sha, X, E)
        print(f"== {name}: H' = G[X] + S' ({fn}, SHA-256 ok), |S'| = {len(S)}, |E(H')| = {len(E) + len(S)}")
        check(name, X, E, S, nb)
    print("ALL CHECKS PASSED")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{time.monotonic() - start:.2f} s, peak RSS {rss} KiB", file=sys.stderr)


if __name__ == "__main__":
    main()
