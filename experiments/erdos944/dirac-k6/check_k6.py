"""Check the six-chromatic witness for Erdős #944 with the Python standard library."""

from functools import cache
from itertools import combinations


ORDER = 21
STEPS = {1, 3, 4, 5, 6}
# Colors on vertices 1 through 20 when vertex 0 is deleted.
PUNCTURED = (3, 0, 3, 0, 1, 2, 1, 2, 4, 3, 4, 3, 0, 1, 0, 1, 2, 4, 2, 4)


def colorable(edges, colors):
    """Try all covers by at most `colors` maximal independent sets.

    Every color class extends to a maximal independent set. Conversely, a
    cover gives a coloring by assigning each vertex to its first covering set.
    """
    neighbors = [0] * ORDER
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a

    independent = [0]
    for v, adjacent in enumerate(neighbors):
        independent += [group | (1 << v) for group in independent if not group & adjacent]
    # A maximal independent set meets every closed neighborhood.
    closed = [adjacent | (1 << v) for v, adjacent in enumerate(neighbors)]
    maximal = [group for group in independent if all(group & hood for hood in closed)]
    largest = max(group.bit_count() for group in maximal)
    containing = [[group for group in maximal if group & (1 << v)] for v in range(ORDER)]

    @cache
    def covered(remaining, available):
        if not remaining:
            return True
        if remaining.bit_count() > available * largest:
            return False
        v = (remaining & -remaining).bit_length() - 1
        return any(covered(remaining & ~group, available - 1) for group in containing[v])

    return covered((1 << ORDER) - 1, colors)


def main():
    edges = frozenset(
        (a, b) for a, b in combinations(range(ORDER), 2)
        if min(b - a, ORDER - (b - a)) in STEPS
    )
    if len(edges) != 105:
        raise AssertionError(f"Expected 105 edges, found {len(edges)}")
    if colorable(edges, 5) or not colorable(edges, 6):
        raise AssertionError("The full graph must have chromatic number six")
    print("The full 21-vertex graph has chromatic number 6.")

    # Use a sixth color at the puncture so the vector also colors the full graph.
    base_coloring = (5, *PUNCTURED)
    for v in range(ORDER):
        coloring = [base_coloring[(x - v) % ORDER] for x in range(ORDER)]
        if {coloring[x] for x in range(ORDER) if x != v} != set(range(5)):
            raise AssertionError(f"Wrong palette after deleting vertex {v}")
        if any(coloring[a] == coloring[b] for a, b in edges):
            raise AssertionError(f"Invalid coloring for vertex deletion {v}")
    print("All 21 vertex deletions have a proper five-coloring.")

    for edge in sorted(edges):
        if colorable(edges - {edge}, 5):
            raise AssertionError(f"Deleting edge {edge} admits a five-coloring")
    print("All 105 single-edge deletions still require six colors.")


if __name__ == "__main__":
    main()
