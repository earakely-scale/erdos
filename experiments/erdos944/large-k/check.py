#!/usr/bin/env python3
"""Exact finite checks for the cubical construction for Erdős problem 944."""

from dataclasses import dataclass
from itertools import combinations, product
from math import comb, gcd, prod


@dataclass
class Grid:
    near: list[frozenset[int]]
    tiles: list[list[int]]  # Puncture at zero, with the tile containing 1 first.


def cyclic_grid(side, radices):
    order = prod(radices) + 1
    dimension = len(radices)
    weights = [prod(radices[:i]) for i in range(dimension)]
    assert side >= 2 and all(base % side == 0 for base in radices)
    assert all(base > 3 * (side - 1) for base in radices)
    offsets = {
        sum(digit * weight for digit, weight in zip(digits, weights)) % order
        for digits in product(range(1 - side, side), repeat=dimension)
    }
    assert len(offsets) == (2 * side - 1)**dimension and 0 in offsets
    assert {(-offset) % order for offset in offsets} == offsets
    near = [
        frozenset((vertex + offset) % order for offset in offsets)
        for vertex in range(order)
    ]

    # Determine a site's tile independently, by ordinary mixed-radix division.
    tiles = [[] for _ in range(prod(base // side for base in radices))]
    for vertex in range(1, order):
        digits = vertex - 1
        color = 0
        color_weight = 1
        for base in radices:
            digits, digit = divmod(digits, base)
            color += (digit // side) * color_weight
            color_weight *= base // side
        assert digits == 0
        tiles[color].append(vertex)
    return Grid(near, tiles)


def edge_histogram(near, vertices, size):
    """Count subsets by their number of nonclose unordered pairs."""
    vertices = sorted(vertices)
    far = [
        sum(1 << j for j, v in enumerate(vertices) if v not in near[u])
        for u in vertices
    ]
    counts = [0] * (comb(size, 2) + 1)

    def extend(start, remaining, chosen, edges):
        if remaining == 0:
            counts[edges] += 1
            return
        for j in range(start, len(vertices) - remaining + 1):
            added = (chosen & far[j]).bit_count()
            extend(j + 1, remaining - 1, chosen | (1 << j), edges + added)

    extend(0, size, 0, 0)
    assert sum(counts) == comb(len(vertices), size)
    return counts


def report_minimum(label, counts, expected):
    minimum = next(i for i, count in enumerate(counts) if count)
    assert minimum == expected, (label, minimum, expected)
    print(f"{label}: {sum(counts):,} subsets, minimum {minimum}, "
          f"attained by {counts[minimum]:,}")


def identify_zeros(blocks):
    """Construct the closed closeness relation of the one-point union."""
    assert blocks
    order = 1 + sum(len(block.near) - 1 for block in blocks)
    near = [set() for _ in range(order)]
    labels = []
    first = 1
    for block in blocks:
        local = [0, *range(first, first + len(block.near) - 1)]
        first += len(block.near) - 1
        labels.append(local)
        for v, neighbors in enumerate(block.near):
            near[local[v]].update(local[w] for w in neighbors)
    assert first == order
    return near, labels


def check_punctures(label, blocks, q, h):
    """Check each partition, then insert its hole and inspect every color class."""
    near, labels = identify_zeros(blocks)
    m = sum(len(block.tiles) for block in blocks)
    vertices = set(range(len(near)))
    assert len(vertices) == q * m + 1
    for hole in range(len(near)):
        active = next(i for i, local in enumerate(labels) if hole in local)
        classes = []
        recipient = sum(len(block.tiles) for block in blocks[:active])
        for i, (block, local) in enumerate(zip(blocks, labels)):
            shift = local.index(hole) if i == active else 0
            for tile in block.tiles:
                classes.append([local[(x + shift) % len(local)] for x in tile])

        assert len(classes) == m and all(len(tile) == q for tile in classes)
        assert {x for tile in classes for x in tile} == vertices - {hole}
        # An m-coloring of the puncture follows if the only monochromatic
        # edges after insertion meet the hole. Their identities also give
        # the deletion certificate on the full graph.
        classes[recipient].append(hole)
        defects = [(u, v) for tile in classes for u, v in combinations(tile, 2)
                   if v not in near[u]]
        assert len(defects) == h and all(hole in pair for pair in defects)
    print(f"{label}: {len(near):,} punctures, {m} colors, "
          f"{h} deleted edges through each hole")
    return near


def check_conductor(dimension):
    """Compute representability by addition, without modular inverses."""
    a, b = 2**dimension, 3**dimension
    conductor = (a - 1) * (b - 1)
    assert gcd(a, b) == 1
    reached = [False] * (conductor + a)
    reached[0] = True
    for m in range(1, len(reached)):
        reached[m] = (m >= a and reached[m - a]) or (m >= b and reached[m - b])
    assert not reached[conductor - 1] and all(reached[conductor:])
    # A run the length of the smaller generator covers all later integers.
    print(f"d={dimension}: generators {a}, {b}, least conductor {conductor:,}")


def check_binary_cubes():
    for dimension in (2, 3):
        q = 2**dimension
        grids = [cyclic_grid(2, (base,) * dimension) for base in (4, 6)]
        whole = []
        for base, grid in zip((4, 6), grids):
            label = f"d={dimension} B={base}"
            check_punctures(label, [grid], q, q // 2)
            # A set with fewer than q/2 edges has a vertex on no edge.
            # Translate it to 0 and select the other q sites close to 0.
            counts = edge_histogram(grid.near, grid.near[0] - {0}, q)
            report_minimum(label + " anchored at 0", counts, q // 2)
            if dimension == 3 and base == 4:
                assert set(grid.tiles[0]) - grid.near[0] == {2, 6, 18, 22}
            if dimension == 2:
                counts = edge_histogram(grid.near, range(len(grid.near)), q + 1)
                report_minimum(label + " unrestricted", counts, q // 2)
                whole.append(counts)

        label = f"d={dimension} one block of each kind"
        union = check_punctures(label, grids, q, q // 2)
        if dimension == 2:
            counts = edge_histogram(union, range(len(union)), q + 1)
            report_minimum(label + " unrestricted", counts, q // 2)
            # The two blocks intersect only at 0, so no (q+1)-set is in both.
            crossing = [n - x - y for n, x, y in zip(counts, *whole)]
            assert all(value >= 0 for value in crossing)
            report_minimum(label + " meeting both exclusive parts", crossing, q - 1)
        else:
            # At the d=3 conductor, 182 = 16*8 + 2*27.
            check_punctures("d=3 conductor, k=183", [grids[0]] * 16 + [grids[1]] * 2,
                            q, q // 2)

    for dimension in range(2, 7):
        check_conductor(dimension)


def check_square_tiles():
    # The two-dimensional construction with growing tile side gives a
    # threshold in k that works simultaneously for all deletion radii.
    factors = [(3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]
    generators = [a * b for a, b in factors]
    representations = {0: []}
    for m in range(1, 36):
        for g in generators:
            if m - g in representations:
                representations[m] = representations[m - g] + [g]
                break
    assert 26 not in representations
    assert all(m in representations for m in range(27, 36))

    for side in (3, 4):
        q = side**2
        grids = {a * b: cyclic_grid(side, (a * side, b * side)) for a, b in factors}
        if side == 3:
            grid = grids[12]
            counts = edge_histogram(grid.near, grid.near[0] - {0}, q)
            report_minimum("side 3, radices 9 and 12, anchored at 0", counts, side)
        for m in range(27, 36):
            blocks = [grids[g] for g in representations[m]]
            check_punctures(f"side {side}, k={m + 1}", blocks, q, side)


if __name__ == "__main__":
    check_binary_cubes()
    check_square_tiles()
