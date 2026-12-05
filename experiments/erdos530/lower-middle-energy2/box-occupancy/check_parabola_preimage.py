"""Exhaust plane maps, parabola parameters, shared template shifts and integer subsets."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product


P = 17
POINTS = [(i, j) for i in range(3) for j in range(3 - i)]
ENCODED = [i + 16 * j for i, j in POINTS]


def strict_sidon(mask):
    values = [n for i, n in enumerate(ENCODED) if mask & (1 << i)]
    sums = [x + y for x, y in combinations_with_replacement(values, 2)]
    return len(sums) == len(set(sums))


def all_maxima():
    """For each possible preimage, maximize over every one of its submasks."""
    masks = range(1 << len(POINTS))
    sidon_masks = [mask for mask in masks if strict_sidon(mask)]
    return [max(s.bit_count() for s in sidon_masks if s & mask == s) for mask in masks]


def shifts_through(template):
    """For each plane cell, list the shifts z whose z + template contains it."""
    sums = {((x + u) % P, (y + v) % P)
            for (x, y), (u, v) in combinations_with_replacement(template, 2)}
    assert len(template) == P and len(sums) == P * (P + 1) // 2
    return {(x, y): [((x - u) % P) * P + (y - v) % P for u, v in template]
            for x, y in product(range(P), repeat=2)}


def preimages_by_shift(cells, shifts):
    masks = bytearray(P ** 2)
    for cell, fibre in cells.items():
        for z in shifts[cell]:
            masks[z] |= fibre
    return masks


def main():
    maxima = all_maxima()
    at_least_two = [int(size >= 2) for size in maxima]
    first = shifts_through([(u, u * u % P) for u in range(P)])
    swapped = shifts_through([(u * u % P, u) for u in range(P)])
    reflected = shifts_through([(u, -u * u % P) for u in range(P)])
    joint_by_rank = [[0] * 4 for _ in range(3)]
    differences = {(i - k, j - l) for i, j in POINTS for k, l in POINTS} - {(0, 0)}
    assert len(differences) == 18
    by_rank = [Counter() for _ in range(3)]
    killed_total = 0

    for a, b, c, d in product(range(P), repeat=4):
        cells = {}
        for k, (i, j) in enumerate(POINTS):
            z = ((a * i + b * j) % P, (c * i + d * j) % P)
            cells[z] = cells.get(z, 0) | (1 << k)
        killed = sum((a * i + b * j) % P == 0 and (c * i + d * j) % P == 0
                     for i, j in differences)
        killed_total += killed
        rank = 2 if (a * d - b * c) % P else int(any((a, b, c, d)))

        # The second template depends on L. Matching array indices use one shift for both.
        left = preimages_by_shift(cells, first)
        right = preimages_by_shift(cells, swapped if rank == 2 else reflected)
        counts = joint_by_rank[rank]
        for x, y in zip(left, right):
            counts[at_least_two[x] + 2 * at_least_two[y]] += 1

        for slope in range(P):
            preimages = [0] * P
            occupied = [0] * P
            for (x, y), fibre in cells.items():
                intercept = (y - x * x - slope * x) % P
                preimages[intercept] |= fibre
                occupied[intercept] += 1
            for mask, hits in zip(preimages, occupied):
                excess = maxima[mask] - hits
                assert 0 <= 2 * excess <= killed
                by_rank[rank][excess] += 1

    hist = Counter()
    for counts in by_rank:
        hist.update(counts)
    assert sum(hist.values()) == P ** 6
    assert hist == {0: 24094304, 1: 42432, 2: 816, 3: 17}
    assert by_rank[1][1] > 0 and set(by_rank[2]) == {0}
    mean = Fraction(sum(k * count for k, count in hist.items()), P ** 6)
    mean_killed = Fraction(killed_total, P ** 4)
    assert mean == Fraction(2595, 1419857)
    assert mean <= mean_killed / 2 == Fraction(len(differences), 2 * P ** 2)
    for rank, counts in enumerate(by_rank):
        print(f"rank {rank}: {dict(sorted(counts.items()))}")
    print(f"all {P ** 6:,} triples: {dict(sorted(hist.items()))}")
    print(f"mean excess = {mean}, mean killed differences = {mean_killed}")
    joint = tuple(map(sum, zip(*joint_by_rank)))
    assert joint == (22067404, 999556, 999556, 71053)
    invertible_maps = (P ** 2 - 1) * (P ** 2 - P)
    rank_sizes = (1, P ** 4 - 1 - invertible_maps, invertible_maps)
    for rank, counts in enumerate(joint_by_rank):
        assert sum(counts) == rank_sizes[rank] * P ** 2
        print(f"shared shifts, rank {rank}: {counts}")
    assert sum(joint) == P ** 6
    print(f"neither, first only, second only, both (integer maximum >= 2): {joint}")


if __name__ == "__main__":
    main()
