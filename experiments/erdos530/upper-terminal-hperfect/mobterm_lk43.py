"""P9cg, Erdős #530. Exact certificates for nonadjacent two-vertex cuts.

Rebuild F, certify the starting graph by LK30 and the LK42 edge lemma,
replay LK41's 20909 example, then check the entire 52-deletion remainder.
Run python3 -IB mobterm_lk43.py in this directory.
"""
import resource
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import mobterm_lk8 as lk8
import mobterm_lk9 as lk9
import mobterm_lk16 as lk16
import mobterm_lk24 as lk24
import mobterm_lk30 as lk30
import mobterm_lk32 as lk32
import mobterm_lk41 as lk41
import mobterm_lk42 as lk42
from mobterm_lk42 import edges_of, induced


def exact(g):
    """Return the stable-set count if HSTAB is integral, otherwise None."""
    V = sorted(g)
    n = len(V)
    assert 0 < n <= 16
    # LK30's integer double description. Only induced odd cycles are needed.
    rows = [(1,) + tuple(-int(x in K) for x in V) for K in lk41.maximal_cliques(g)]
    rows += [(len(C) // 2,) + tuple(-int(x in C) for x in V) for C in lk41.odd_holes(g)]
    rays = lk30.vertices(n, rows)
    assert all(r[0] > 0 for r in rays)
    if any(any(x not in (0, r[0]) for x in r[1:]) for r in rays):
        return None
    edges = edges_of(g)
    stable = set()
    for k in range(n + 1):
        for S in combinations(V, k):
            if all(u not in S or v not in S for u, v in edges):
                stable.add((1,) + tuple(int(v in S) for v in V))
    assert set(rays) == stable
    return len(stable)


def paths(g, u, v):
    """All chordless u-v paths, growing one end."""
    def visit(P):
        if P[-1] == v:
            yield P
            return
        for w in sorted(g[P[-1]]):
            if w not in P and g[w].isdisjoint(P[:-1]):
                yield from visit(P + (w,))
    yield from visit((u,))


def augment(g, u, v, k):
    assert k in (2, 3) and v not in g[u] and u != v
    P = (u, *range(max(g) + 1, max(g) + k), v)
    h = {x: set(g.get(x, ())) for x in set(g) | set(P)}
    for x, y in zip(P, P[1:]):
        h[x].add(y)
        h[y].add(x)
    return h


def two_cut(g, interior, u, v, base=None):
    """Check A+P2 and A+P3 directly. On O check the parities seen in A.

    If supplied, base must induce a previously certified h-perfect graph
    in g. We exhibit O with each required path as an induced subgraph of it.
    Otherwise check both augmentations of O directly (small controls).
    """
    K = {u, v}
    assert len(K) == 2 and K <= g.keys() and v not in g[u]
    assert interior and interior < g.keys() - K
    assert set.union(*(g[x] for x in interior)) - interior == K
    A = induced(interior | K, g)
    O = induced(g.keys() - interior, g)
    pp = list(paths(A, u, v))
    assert pp
    print(f"  cut {u}, {v}: A has {len(A)} sites, {len(edges_of(A))} edges, O has {len(O)} sites")
    print(f"  induced paths in A: {pp}")
    if base is not None:
        assert O.keys() <= base <= g.keys()
    for k in (2, 3):
        n = exact(augment(A, u, v, k))
        print(f"  A + P{k}: " + (f"{n} stable sets, integral" if n else "fractional"))
        if n is None:
            return False
        if base is None:
            m = exact(augment(O, u, v, k))
            if m is None:
                return False
            print(f"  O + P{k}: {m} stable sets, integral")
        elif any((len(P) - 1) % 2 == k % 2 for P in pp):
            Q = next((P for P in pp if len(P) == k + 1 and set(P) <= base), None)
            if Q is None:
                return False
            # Internal vertices have no outside neighbours off the cut.
            assert set(edges_of(induced(O.keys() | set(Q), g))) == (
                set(edges_of(O)) | {tuple(sorted(e)) for e in zip(Q, Q[1:])})
            print(f"  O + P{k}: induced in base via {Q}")
    return True


def controls():
    # Four paths of lengths 2,3,2,3. Both sides require both parities.
    theta = lk42.adj([(0, 2), (2, 1), (0, 3), (3, 4), (4, 1),
                      (0, 5), (5, 1), (0, 6), (6, 7), (7, 1)])
    print("Control: four paths")
    assert two_cut(theta, {2, 3, 4}, 0, 1) and exact(theta)
    rim = [(i, i + 1) for i in range(4)]
    fan = rim + [(5, i) for i in range(5)]
    assert exact(lk42.adj(fan + [(0, 4)])) is None  # odd wheel W5
    # Both sides pass individually. Replacing one rim edge by five
    # edges leaves a non-h-perfect graph with a genuine nonedge cut.
    G = lk42.adj(fan + [(0, 6), (6, 7), (7, 8), (8, 9), (9, 4)])
    print("Control: subdivided W5")
    assert exact(lk42.adj(fan)) and exact(induced({0, 4, 6, 7, 8, 9}, G))
    assert exact(G) is None and not two_cut(G, {1, 2, 3, 5}, 0, 4)
    print("  W5 and subdivided W5 rejected")


def starting_graph(U, nb, T):
    """Replay the large base F - (T - {-24513}) including LK42's special piece."""
    blocks, cuts, kinds, bad = lk30.decompose(U, nb, T - {-24513}, [])
    P, = bad
    V = sorted(lk24.adj_of(P))
    assert len(V) == 39 and len(P) == 64 and V[21] == -24513
    assert {tuple(sorted(e)) for e in P} == set(edges_of(induced(set(V), nb)))
    index = {x: i for i, x in enumerate(V)}
    h = lk42.adj([(index[x], index[y]) for x, y in P])
    assert len(max(lk41.maximal_cliques(h), key=len)) == 3
    assert lk42.lemma_applies(h, lk42.grid_rotation(h), lk42.F_, lk42.E1, lk42.E2)
    print(f"Base: {blocks} blocks, clique cuts {sorted(cuts.items())}, {sorted(kinds.items())}")
    print("  remaining 39-site piece: LK42 edge lemma checked")
    return U - (T - {-24513})


# (residue mod 191, first site, last site, replacement deletions)
PATCHES = [
    (72, 12678, 21273, {14397, 14588, 15352, 15543, 15734, 15925, 16498,
                        16689, 18026, 18217, 20127, 20509, 21082}),
    (99, 12323, 21682, {12705, 12896, 14806, 14997, 17098, 18053, 21300, 21682}),
    (108, 13287, 20545, {14433, 14624, 16152, 16534, 16725, 16916, 17871,
                          18062, 19590, 19972, 20545}),
]


def clique_pieces(g):
    """Block and clique decomposition, with an exact test on every leaf."""
    stack = lk9.blocks(set(g), g)
    assert Counter(tuple(sorted(e)) for B in stack for e in B) == Counter(edges_of(g))
    sizes = Counter()
    while stack:
        B = stack.pop()
        split = lk24.split(B)
        if split:
            stack.extend(split[1])
        else:
            h = lk42.adj(B)
            count = exact(h)
            assert count is not None
            sizes[len(h), len(B), count] += 1
    return sorted(sizes.items())


def check_remainder(U, nb, T, base):
    D = T - {-24513, 20909, 21864, 22246, 22437, 22819} | {20336}
    regions = []
    for r, lo, hi, remove in PATCHES:
        V = {z for z in U if lo <= z <= hi and z % 191 == r}
        assert remove <= V and all(V.isdisjoint(W) for W in regions)
        print(f"Residue {r}: {len(V)} sites, {len(D & V)} -> {len(remove)} deletions")
        regions.append(V)
        D = (D - V) | remove
    assert D <= U and len(D) == 52
    print(f"T52 = {sorted(D)}")
    V = U - D
    print(f"F - T52: {len(V)} sites, {len(edges_of(induced(V, nb)))} edges")
    # Peel off the components one at a time. Retain their attachment
    # cliques in the outside graph, so we can glue in reverse order.
    for W in regions:
        for C in lk24.components(induced(W - D, nb), set()):
            K = {x for x in C if nb[x] & (V - C)}
            assert all(y in nb[x] for x, y in combinations(K, 2))
            leaves = clique_pieces(induced(C, nb))
            print(f"  sites={len(C)}, attachment {sorted(K)}, leaves {leaves}")
            V -= C - K
    interior = {20527, 20718, 20909, 21482, 21673, 21864, 22055, 22246, 22437,
                22628, 22819, 23201}
    assert two_cut(induced(V, nb), interior, 23010, 23392, base & V)
    print("tau_nhp(F) <= 52 [exact computation + paper proof]")


def main():
    start = time.monotonic()
    controls()
    sites, _, E = lk8.core()
    _, U, edges, _ = lk16.replay_full(sites, E)
    U, T = set(U), set(lk32.T)
    assert len(U) == 2403 and len(edges) == 3077 and len(T) == 66 and T <= U
    nb = lk24.adj_of(edges)
    assert nb.keys() <= U
    print(f"LK16 F: {len(U)} sites, {len(edges)} edges")
    base = starting_graph(U, nb, T)
    print("LK41: return 20909")
    V = U - (T - {20909})
    assert two_cut(induced(V, nb), {20336, 20527, 20718, 20909, 21482, 21673, 22055},
                   22628, 23774, base & V)
    check_remainder(U, nb, T, base)
    print("ALL CHECKS PASSED")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"{time.monotonic() - start:.2f} s, peak RSS {rss} KiB", file=sys.stderr)


if __name__ == "__main__":
    main()
