"""Exhaust every F_17 plane map, slope, intercept and eligible integer subset."""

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


def main():
    maxima = all_maxima()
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


if __name__ == "__main__":
    main()
