"""Verify the stable-set polytope of every two-length edge subset on eight sites."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import random
import sys


SHARP = Path(__file__).resolve().parents[1]
CENSUS = SHARP.parent / "terminal-census"
sys.path[:0] = [str(SHARP / "search"), str(SHARP / "exact7"), str(CENSUS)]
from census import antihole_point, holes, max_cliques, wheel_point
from chain import first_reduction
from fastrefine import refine
from graphs import atoms, canon, induced, is_induced_cycle
from verify_facets import verify_graph


def adjacency_masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def neighbour_sets(adj):
    return {v: {u for u in range(len(adj)) if mask >> u & 1}
            for v, mask in enumerate(adj)}


def check_polytope(adj):
    """Clip the unit cube by the h-perfect relaxation and compare all vertices."""
    vertices = range(len(adj))
    neighbours = neighbour_sets(adj)
    rows = [(tuple(-int(u == v) for u in vertices), 0) for v in vertices]
    for clique in max_cliques(vertices, neighbours):
        rows.append((tuple(int(v in clique) for v in vertices), 1))
    for cycle in holes(vertices, neighbours, len(adj)):
        if len(cycle) % 2:
            rows.append((tuple(int(v in cycle) for v in vertices), len(cycle) // 2))
    return verify_graph(adj, rows)


def check_edge_subsets():
    sites = range(8)
    canonical_atom = cache(canon)
    classes = Counter()
    total_graphs = 0
    for a, b in combinations(range(1, 5), 2):
        support = [(u, v) for u, v in combinations(sites, 2) if v - u in (a, b)]
        local = Counter()
        count = 0
        for size in range(len(support) + 1):
            for edges in combinations(support, size):
                adj = adjacency_masks(len(sites), edges)
                for piece in atoms(adj):
                    local[canonical_atom(induced(adj, piece))] += 1
                count += 1
        assert count == 1 << ((8 - a) + (8 - b))
        total_graphs += count
        classes.update(local)
        print(f"lengths {a},{b} | {len(support)} allowed edges | {count} edge subsets | "
              f"{local.total()} atom occurrences | {len(local)} atom classes")
    assert total_graphs == 17920

    by_order = Counter()
    hull_vertices = 0
    for adj in sorted(classes):
        hull_vertices += check_polytope(adj)
        by_order[len(adj)] += 1
    print("Atom classes by number of vertices", sorted(by_order.items()))
    print(f"Exact cube clipping recovered {hull_vertices} stable-set vectors across "
          f"{len(classes)} atom classes. All {total_graphs} graph/length-pair cases are h-perfect.")


def check_saved_cycle():
    with (CENSUS / "reach_500.jsonl").open() as stream:
        hit, = (row for row in map(json.loads, stream)
                if row["event"] == "hit" and row["restart"] == 0 and row["step"] == 188)
    rng = random.Random(hit["chain_seed"])
    host, sample, _ = first_reduction(hit["M"], hit["target"], len(hit["T"]), rng)
    assert hit["M"] == 500 and sample == hit["T"]
    _, _, _, edges, _, _, _ = refine(host, hit["target"], 3)
    saved, = hit["certificates"]["second"]["odd_holes"]
    sites = sorted(saved["vertices"])
    selected = {tuple(sorted(edge)) for edge in edges if edge.issubset(sites)}
    assert selected == {tuple(edge) for edge in saved["induced_edges"]}
    assert sites == list(range(485, 498, 2))
    lengths = Counter(v - u for u, v in selected)
    assert lengths == {4: 5, 10: 2}
    adj = adjacency_masks(len(sites), [(sites.index(u), sites.index(v)) for u, v in selected])
    assert is_induced_cycle(adj, range(7))
    nstable = check_polytope(adj)
    assert nstable == 29
    print(f"Saved M=500 second-stage C7 on {sites} has (length, edges) "
          f"{sorted(lengths.items())} and is h-perfect with {nstable} stable-set vectors.")


def check_obstructions():
    # Use the integer labels in the sharp three-length example.
    rim, hub = [0, 1, 4, 5, 3], 2
    edges = list(zip(rim, rim[1:] + rim[:1])) + [(hub, v) for v in rim]
    assert {abs(u - v) for u, v in edges} == {1, 2, 3}
    adj = neighbour_sets(adjacency_masks(6, edges))
    value, alpha = wheel_point(rim, hub, adj)
    assert (value, alpha) == (Fraction(12, 5), 2)
    print(f"W5 with lengths 1,2,3 fails h-perfection. At x_rim=2/5 and x_hub=1/5, "
          f"weights 1 on the rim and 2 on the hub give {value} > alpha_w={alpha}.")

    vertices = range(7)
    edges = [(u, v) for u, v in combinations(vertices, 2) if v - u not in (1, 6)]
    adj = neighbour_sets(adjacency_masks(7, edges))
    value, alpha = antihole_point(vertices, adj)
    assert (value, alpha) == (Fraction(7, 3), 2)
    print(f"The complement of C7 fails h-perfection. At uniform x=1/3, "
          f"unit weights give {value} > alpha={alpha}.")


if __name__ == "__main__":
    check_edge_subsets()
    check_saved_cycle()
    check_obstructions()
