"""Reconstruct Kitamura's Cayley graph and exhaust its three-colouring problems."""

from hashlib import sha256
from itertools import permutations


def cayley_graph():
    """Vertex number is lexicographic permutation rank plus 24 times its C2 bit."""
    perms = list(permutations(range(4)))
    rank = {p: i for i, p in enumerate(perms)}
    # A generator swaps the indicated positions in the one-line permutation:
    # this is right multiplication. The second component adds the bit modulo 2.
    generators = (
        (((2, 3),), 0),
        (((1, 2),), 0),
        (((0, 1), (2, 3)), 0),
        (((0, 2),), 0),
        ((), 1),
        (((0, 2), (1, 3)), 1),
    )
    graph = []
    for bit in range(2):
        for p in perms:
            neighbors = []
            for swaps, flip in generators:
                q = list(p)
                for i, j in swaps:
                    q[i], q[j] = q[j], q[i]
                neighbors.append(rank[tuple(q)] + 24 * (bit ^ flip))
            graph.append(tuple(sorted(neighbors)))
    return graph


def coloring(graph, count, deleted=None):
    """Return a proper coloring or None after trying all admissible branches."""
    colors = [-1] * len(graph)
    remaining = [v for v in range(len(graph)) if v != deleted]

    def search(vertices):
        if not vertices:
            return True
        # Minimum number of available colors first. Ties use vertex number.
        chosen = None
        best = None
        for v in vertices:
            used = {colors[u] for u in graph[v]}
            allowed = [c for c in range(count) if c not in used]
            if not allowed:
                return False
            if best is None or len(allowed) < len(best):
                chosen, best = v, allowed
        rest = [v for v in vertices if v != chosen]
        for c in best:
            colors[chosen] = c
            if search(rest):
                return True
        colors[chosen] = -1
        return False

    if search(remaining):
        return colors
    return None


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_coloring(graph, colors, count, deleted=None):
    require(colors is not None, f"missing {count}-coloring with puncture {deleted}")
    for v, neighbors in enumerate(graph):
        if v == deleted:
            continue
        require(0 <= colors[v] < count, f"invalid color at {v}")
        for w in neighbors:
            if w != deleted:
                require(colors[v] != colors[w], f"color clash at {v},{w}")


def color_string(colors):
    """Display the colors in vertex order, with a dash at the deleted vertex."""
    return "".join("-" if c < 0 else str(c) for c in colors)


def main():
    graph = cayley_graph()
    require(len(graph) == 48, "wrong group order")
    print("PASS 48 vertices")
    require(graph[0] == (1, 2, 7, 14, 24, 40), "wrong generator labels")
    print("PASS identity neighbors", *graph[0])
    for v, neighbors in enumerate(graph):
        require(len(set(neighbors)) == 6 and v not in neighbors, f"bad neighbors at {v}")
        require(all(v in graph[w] for w in neighbors), f"bad symmetry at {v}")
    print("PASS 6-regular simple graph")
    edges = [(v, w) for v in range(48) for w in graph[v] if v < w]
    require(len(edges) == 144, "wrong edge count")
    print("PASS 144 unordered edges")
    # One byte per neighbor, rows in vertex order, each row sorted.
    digest = sha256(bytes(w for row in graph for w in row)).hexdigest()
    require(digest == "e0e1049085baf183f6d716212d44e6c29716345a5dc3ab761c900c23b90b91fb",
            "adjacency differs from the pinned neighbor table")
    print(f"PASS adjacency SHA-256 {digest} matches Kitamura's table")

    full = coloring(graph, 4)
    verify_coloring(graph, full, 4)
    require(coloring(graph, 3) is None, "unexpected 3-coloring of the full graph")
    print("PASS chromatic number 4 (exhausted the 3-color search)")
    print("  4-coloring", color_string(full))

    for v in range(48):
        colors = coloring(graph, 3, deleted=v)
        verify_coloring(graph, colors, 3, deleted=v)
        print(f"  G-{v:02d}", color_string(colors))
    print("PASS all 48 vertex deletions have verified 3-colorings")

    for v, w in edges:
        # Delete exactly the two incidences of this undirected edge.
        punctured = graph.copy()
        punctured[v] = tuple(u for u in graph[v] if u != w)
        punctured[w] = tuple(u for u in graph[w] if u != v)
        require(coloring(punctured, 3) is None, f"3-colorable after deleting {v},{w}")
    print("PASS none of the 144 edge deletions is 3-colorable")


if __name__ == "__main__":
    main()
