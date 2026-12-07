"""Check the two-by-two square graph for sides 2, 3 and 4."""

from collections.abc import Iterable
from itertools import combinations, product
from math import comb


def neighbor_masks(side: int) -> list[int]:
    order = 4 * side**2 + 1
    digits = range(1 - side, side)
    short = {(i + 2 * side * j) % order for i in digits for j in digits}
    return [
        sum(1 << y for y in range(order) if (y - x) % order not in short)
        for x in range(order)
    ]


def edge_count(neighbors: list[int], vertices: Iterable[int]) -> int:
    chosen = 0
    edges = 0
    for x in vertices:
        edges += (neighbors[x] & chosen).bit_count()
        chosen |= 1 << x
    return edges


def check_partition(side: int, neighbors: list[int], tile: set[int]) -> None:
    order = len(neighbors)
    covered = set()
    for col, row in product(range(2), repeat=2):
        shift = 1 + side * col + 2 * side**2 * row
        sites = {(x + shift) % order for x in tile}
        if len(sites) != side**2 or covered & sites or edge_count(neighbors, sites):
            raise AssertionError(f"s={side} failed the independent tile check at shift {shift}")
        covered.update(sites)
    if covered != set(range(1, order)):
        raise AssertionError(f"s={side} tiles do not cover precisely the nonzero sites")


def search(side: int, neighbors: list[int]) -> tuple[int, int]:
    """Count visited nodes and the target sets ruled out at their first pruned prefix."""
    order = len(neighbors)
    bits = [1 << x for x in range(order)]
    # After choosing x, exactly this many ways remain to choose k larger sites.
    completions = [[comb(order - x - 1, k) for x in range(order)] for k in range(side**2)]
    nodes = 0
    ruled_out = 0

    def visit(chosen: int, start: int, left: int, edges: int) -> None:
        nonlocal nodes, ruled_out
        nodes += 1
        if left == 0:
            witness = [x for x in range(order) if chosen & bits[x]]
            raise AssertionError(f"s={side} counterexample {witness} spans {edges} edges")
        weights = completions[left - 1]
        for x in range(start, order - left + 1):
            new_edges = edges + (neighbors[x] & chosen).bit_count()
            if new_edges < side:
                visit(chosen | bits[x], x + 1, left - 1, new_edges)
            else:
                ruled_out += weights[x]

    visit(1, 1, side**2, 0)  # The root contains vertex 0.
    return nodes, ruled_out


def main() -> None:
    for side, expected_nodes in ((2, 82), (3, 29_109), (4, 33_144_835)):
        order = 4 * side**2 + 1
        neighbors = neighbor_masks(side)
        total = comb(order - 1, side**2)
        if side == 2:
            counts = [
                edge_count(neighbors, (0, *tail)) for tail in combinations(range(1, order), 4)
            ]
            if len(counts) != total or min(counts) != side:
                raise AssertionError("s=2 exhaustive minimum or subset count disagrees")
            print(f"PASS s=2 unpruned sets={len(counts)} minimum={min(counts)}")

        tile = {i + 2 * side * j for i in range(side) for j in range(side)}
        check_partition(side, neighbors, tile)
        print(f"PASS s={side} four independent tiles partition the {order - 1} nonzero sites")

        nodes, ruled_out = search(side, neighbors)
        if nodes != expected_nodes or ruled_out != total:
            raise AssertionError(
                f"s={side} DFS visited {nodes} nodes and ruled out {ruled_out} sets"
            )
        print(f"PASS s={side} N={order} DFS nodes={nodes} sets_containing_0={ruled_out} bad_sets=0")

        witness = sorted(tile | {side})
        edges = edge_count(neighbors, witness)
        if len(witness) != side**2 + 1 or edges != side:
            raise AssertionError(
                f"s={side} candidate minimizer has size {len(witness)} and {edges} edges"
            )
        print(f"PASS s={side} minimum={edges} attained on {witness}")


if __name__ == "__main__":
    main()
