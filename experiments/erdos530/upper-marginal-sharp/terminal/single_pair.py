"""Check subgraphs supported by one recorded pair against the accepted graph census."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys


CENSUS = Path(__file__).resolve().parents[2] / "terminal-census"
sys.path.insert(0, str(CENSUS))
from census import holes, hperfect_report, max_cliques
from chain import first_reduction
from fastrefine import refine


def predicted_odd_cycle(step, total, edges):
    """The central path closed by the innermost retained reflection edge, if complete."""
    if total % 2:
        return None
    center = total // 2
    radii = [center - x for x, y in edges
             if x + y == total and (center - x) % step == 0]
    if not radii:
        return None
    radius = min(radii)
    path = range(center - radius, center + radius + step, step)
    if all((x, y) in edges for x, y in zip(path, path[1:])):
        return frozenset(path)
    return None


def adjacency(vertices, edges):
    adj = {v: set() for v in vertices}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def check_graph(step, total, vertices, edges):
    adj = adjacency(vertices, edges)
    actual = {cycle for cycle in holes(vertices, adj, len(vertices)) if len(cycle) % 2}
    actual.update(frozenset((x, y, z))
                  for x, y in edges for z in adj[x] & adj[y] if y < z)
    expected = predicted_odd_cycle(step, total, edges)
    assert actual == ({expected} if expected else set()), (step, total, edges, actual, expected)
    report = hperfect_report(vertices, adj, len(vertices))
    assert report["certified"] == "h-perfect" and report["delete_ub"] == 0, report
    return len(expected) if expected else 0


def all_edge_subsets(step, total, vertices):
    support = []
    a, b = (total - step) // 2, (total + step) // 2
    record_pair = (total - step) % 2 == 0 and a not in vertices and b not in vertices
    for x, y in combinations(sorted(vertices), 2):
        eligible = y - x == step or x + y == total
        if record_pair:
            # Four distinct integers balance only between the outer and the inner pairs.
            p, q, r, s = sorted((a, b, x, y))
            assert eligible == (p + s == q + r)
        if eligible:
            support.append((x, y))
    counts = Counter()
    for size in range(len(support) + 1):
        for selected in combinations(support, size):
            counts[check_graph(step, total, vertices, set(selected))] += 1
    # Count each odd length independently by the 3j edges the innermost cycle fixes.
    total_subsets = 2 ** len(support)
    expected = Counter({0: total_subsets})
    center = total // 2
    if total % 2 == 0 and center in vertices:
        j = 1
        while center - j * step in vertices and center + j * step in vertices:
            expected[2 * j + 1] = 2 ** (len(support) - 3 * j)
            expected[0] -= expected[2 * j + 1]
            j += 1
    assert counts.total() == total_subsets and counts == expected, (step, total, counts, expected)
    return counts


def sharp_examples():
    # With only the end rung retained, all these vertices form an induced odd cycle.
    lengths = []
    for j in range(1, 8):
        center = 2 * j + 1
        path = list(range(1, 4 * j + 2, 2))
        edges = set(zip(path, path[1:])) | {(path[0], path[-1])}
        assert all(y - x == 2 or x + y == 2 * center for x, y in edges)
        lengths.append(check_graph(2, 2 * center, set(path), edges))
        if j == 2:
            vertices = set(path)
            adj = adjacency(vertices, edges)
            omega = max(map(len, max_cliques(vertices, adj)))
            index = {v: i for i, v in enumerate(path)}
            edge_indices = [(index[x], index[y]) for x, y in edges]
            chi = next(k for k in (1, 2, 3) if any(
                all(colours[i] != colours[j] for i, j in edge_indices)
                for colours in product(range(k), repeat=5)))
            assert (omega, chi) == (2, 3)
            print("Pentagon is h-perfect with clique number", omega, "and chromatic number", chi)
    assert lengths == list(range(3, 16, 2))
    print("Sharp examples have induced cycle lengths", lengths)


def controls():
    rim = range(5)
    wheel = {(i, (i + 1) % 5) for i in rim} | {(i, 5) for i in rim}
    vertices = set(range(6))
    report = hperfect_report(vertices, adjacency(vertices, wheel))
    assert report["certified"] == "NOT h-perfect" and report["delete_lb"] == 1
    print("The census verdict for a five-cycle with a hub is", report["certified"])

    with (CENSUS / "reach_500.jsonl").open() as stream:
        hit = next(row for row in map(json.loads, stream)
                   if row["event"] == "hit" and row["restart"] == 0 and row["step"] == 188)
    host, _, _ = first_reduction(hit["M"], hit["target"], len(hit["T"]),
                                 random.Random(hit["chain_seed"]))
    _, _, _, edges, origins, _, _ = refine(host, hit["target"], 3)
    saved, = hit["certificates"]["second"]["odd_holes"]
    vertices = set(saved["vertices"])
    induced = {e for e in edges if e <= vertices}
    assert len(vertices) == len(induced) == 7
    assert induced == {frozenset(e) for e in saved["induced_edges"]}
    witnesses = Counter()
    at_vertex = {v: set() for v in vertices}
    for edge in induced:
        rule, pair = origins[edge]
        x, y = sorted(edge)
        a, b = pair
        assert rule == "4yes" and y - x == b - a
        witnesses[a, b] += 1
        for vertex in edge:
            at_vertex[vertex].add((a, b))
    assert witnesses == {(21, 25): 5, (316, 326): 2}
    assert sorted(vertices) == list(range(485, 498, 2))
    mixed = sorted(v for v, pairs in at_vertex.items() if len(pairs) > 1)
    assert mixed == [485, 487, 495, 497]
    print("Reachable second-stage C7 edge counts by recorded pair", sorted(witnesses.items()))
    print("Vertices incident to both pairs on this cycle", mixed)


def main():
    interval = set(range(-4, 5))
    counts = Counter()
    for step in range(1, 10):
        for total in range(-8, 9):
            counts.update(all_edge_subsets(step, total, interval))
    print("[-4, 4], steps 1..9 and sums -8..8 give", counts.total(), "graphs,",
          "by induced odd-cycle length (0 = none)", sorted(counts.items()))
    vertices = set(range(1, 12))
    counts = Counter()
    for a, b in combinations(sorted(vertices), 2):
        counts.update(all_edge_subsets(b - a, a + b, vertices - {a, b}))
    print("[1, 11], all 55 pairs give", counts.total(), "graphs,",
          "by induced odd-cycle length (0 = none)", sorted(counts.items()))
    folded = all_edge_subsets(2, 18, set(range(1, 18, 2)))
    assert folded.total() == 2 ** 12
    print("Midpoint 9, four rungs give", folded.total(), "graphs,",
          "by induced odd-cycle length (0 = none)", sorted(folded.items()))
    sharp_examples()
    controls()


if __name__ == "__main__":
    main()
