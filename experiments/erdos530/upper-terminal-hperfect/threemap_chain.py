"""Replay the ordinary predecessor of each THREEMAP §4 final-table row."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

import threemap_reach as host
from threemap import atom_by_ab, certify
from twomap import connected, graph


def ordinary_loads(sites, level):
    """Before the first query every additive four-set is active."""
    quads = host.additive_quads(sites)
    pairs = Counter(p for q in quads for p in combinations(q, 2))
    vertices = Counter(v for q in quads for v in q)
    _, _, _, t4, t5 = host.thresholds(level, "ordinary")
    heavy = {frozenset(p) for p, n in pairs.items() if n >= t4}
    assert max(vertices.values()) < t5
    return len(quads), heavy, max(pairs.values()), max(vertices.values())


def replay(row, ordinary_no_pair=None):
    name, core, signature, weights, alpha = row
    level = 5
    ell = level**2
    m = level**8
    M = m**2
    threshold = host.thresholds(level, "final")[3]
    C, I, marks, pads, classes, shift, _ = host.build(core, signature, threshold, level)
    sites = [v + shift for v in C]
    target = [v + shift for v in I]
    X = {v + shift for v in core}
    assert min(sites) == 1 and max(sites) == M
    assert len(sites) < 4 * m and len(target) == 6
    assert len({a + b for a, b in combinations_with_replacement(target, 2)}) == 21

    nq, heavy, pair_peak, vertex_peak = ordinary_loads(sites, ell)
    expected_no = {}
    if ordinary_no_pair is not None:
        edge = frozenset(v + shift for v in ordinary_no_pair)
        expected_no[edge] = "4no"
    assert heavy == expected_no.keys()
    U1, _, F1, E1, origins1, steps1, nq1 = host.refine(
        sites, target, ell, table="ordinary", check=True)
    assert nq1 == nq and steps1 == 1 + len(heavy)
    assert not F1 and E1 == heavy and origins1 == expected_no
    handoff = sorted(U1.union(F1))
    assert handoff == sites

    U, adj, F, E, origins, steps, nq2 = host.refine(
        handoff, target, level, table="final", check=True)
    order = sorted(signature, key=marks.__getitem__)
    assert F == [v + shift for label in order for v in marks[label]]
    assert set(F) == set(target) and U == set(handoff) - set(F)
    assert steps == len(order) + 1 and nq2 == nq

    # The first mark takes an edge belonging to two classes (the TTR shared pair).
    expected = {}
    for label in order:
        record = tuple(v + shift for v in marks[label])
        for a, b in classes[label] + pads[label]:
            expected.setdefault(frozenset((a + shift, b + shift)), ("4yes", record))
    assert E == expected.keys() and origins == expected
    assert X <= U and all(adj[v] <= X for v in X)
    core_graph = graph(X, lambda a, b: b in adj[a])
    assert connected(core_graph, (1 << len(X)) - 1)
    assert core_graph == graph(core, lambda a, b: host.relation(a, b, signature))
    core_edges = [e for e in E if e <= X]
    assert {origins[e][1] for e in core_edges} == {
        tuple(v + shift for v in marks[label]) for label in signature}
    best, value = certify(core_graph, weights)
    assert best == alpha and atom_by_ab(core_graph)

    print(f"{name}: input={len(sites)} quads={nq} max_pair={pair_peak} max_vertex={vertex_peak}")
    print(f"  ordinary: rule4_no={ordinary_no_pair} F1={len(F1)} handoff={len(handoff)}")
    print(f"  final: rule4_yes={order} F={len(F)} U={len(U)} E={len(E)} "
          f"component={len(X)}v/{len(core_edges)}e alpha={best} x(V)={value}")


if __name__ == "__main__":
    replay(host.ttr(), ordinary_no_pair=(-1, 1))
    replay(host.ttt(4))
    replay(host.ttt(6))
    print("All three two-stage replays passed.")
