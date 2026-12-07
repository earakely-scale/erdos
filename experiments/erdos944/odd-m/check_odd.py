"""Exact checks for the odd circulant in Erdős #944. Uses the standard library."""

from itertools import combinations
from math import comb


def signed_steps(modulus, distances):
    return {sign * d % modulus for d in distances for sign in (-1, 1)}


def tiles_at_zero(m):
    n = 4 * m + 1
    pairs = ((3, 4), (5, 8), (9, 10), (14, 15)) if m % 4 == 1 else (
        (1, 4), (7, 8), (10, 11), (13, 14)
    )
    tiles = []
    starts = set()
    for base in range(0, n, 16):
        for a, b in pairs:
            if base + a >= n:
                continue
            assert base + b < n
            x, y = base + a, base + b
            starts.update((x, y))
            tiles.append((x, y, (x + 8) % n, (y + 8) % n))
    walk = [8 * j % n for j in range(1, n)]
    assert starts == set(walk[::2])
    assert len(tiles) == m and sorted(walk) == list(range(1, n))
    assert sorted(v for tile in tiles for v in tile) == list(range(1, n))
    return tiles


def check_punctures(m):
    n = 4 * m + 1
    shifts = signed_steps(n, (1, 3, 5, 7, 8, 9, 11))
    original = signed_steps(n, (4, *range(2 * m - 5, 2 * m + 1)))
    assert shifts == {2 * d % n for d in original}
    tiles = tiles_at_zero(m)
    assert all((b - a) % n in shifts for tile in tiles for a, b in combinations(tile, 2))
    for v in range(n):
        vertices = [(a + v) % n for tile in tiles for a in tile]
        assert v not in vertices and len(set(vertices)) == n - 1
    return n


def five_set_check(m):
    """Translate one vertex to zero, then count edges among all five vertices."""
    n = 4 * m + 1
    close = signed_steps(n, (1, 3, 5, 7, 8, 9, 11))
    edge = [[i != j and (j - i) % n not in close for j in range(n)] for i in range(n)]
    least = 10
    for a, b, c, d in combinations(range(1, n), 4):
        count = sum((edge[0][a], edge[0][b], edge[0][c], edge[0][d],
                     edge[a][b], edge[a][c], edge[a][d], edge[b][c],
                     edge[b][d], edge[c][d]))
        least = min(least, count)
    return comb(n - 1, 4), least


def check_five_sets_at_center(m):
    """A five-set with at most one graph edge has three isolated vertices.
    Translate one isolated vertex to zero. The other four vertices must then
    lie in the close neighborhood below.
    """
    n = 4 * m + 1
    close = signed_steps(n, (1, 3, 5, 7, 8, 9, 11))
    candidates = 0
    for four in combinations(sorted(close), 4):
        edges = sum((y - x) % n not in close for x, y in combinations(four, 2))
        assert edges >= 2, (m, four, edges)
        candidates += 1
    return candidates


def main():
    for m in (5, 7, 9, 11, 13):
        count, least = five_set_check(m)
        print(f"m={m}, n={4*m+1}: {count} five-sets through zero, minimum {least} edges")
        if m == 5:
            assert least < 2
        else:
            assert least >= 2
    parameters = range(7, 130, 2)
    candidates = sum(check_five_sets_at_center(m) for m in parameters)
    punctures = sum(check_punctures(m) for m in parameters)
    print(f"Verified {candidates} candidates centered at an isolated vertex and all {punctures} "
          f"punctures for the {len(parameters)} odd m from 7 to 129.")


if __name__ == "__main__":
    main()
