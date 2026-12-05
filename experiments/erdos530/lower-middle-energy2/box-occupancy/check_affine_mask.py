"""Check affine target-set probabilities and binomial moments by exhaustive enumeration."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def affine_maps(p, points, target_dimension):
    """Image table for every affine map from the source plane, with its translation."""
    target = list(product(range(p), repeat=target_dimension))
    index = {y: i for i, y in enumerate(target)}
    for u, v, z in product(target, repeat=3):
        yield tuple(index[tuple((x * a + y * b + c) % p for a, b, c in zip(u, v, z))]
                    for x, y in points)


def submasks(mask):
    """Enumerate all subsets, including the empty set."""
    subset = mask
    while True:
        yield subset
        if subset == 0:
            return
        subset = (subset - 1) & mask


def affine_rank(p, rows):
    if len(rows) <= 1:
        return 0
    (x, y), (u, v) = rows[:2]
    return 2 if any(((u - x) * (b - y) - (v - y) * (a - x)) % p
                    for a, b in rows[2:]) else 1


def source_data(p, points):
    cardinality = len(points)
    ranks = []
    for mask in range(1 << cardinality):
        rows = [x for i, x in enumerate(points) if mask & (1 << i)]
        ranks.append(affine_rank(p, rows))
    strata = [Counter((t.bit_count(), ranks[t]) for t in submasks(x))
              for x in range(1 << cardinality)]
    return ranks, strata


def check_assignments(maps, q, ranks):
    """Count labelled image tuples individually on every affine-independent subset."""
    independent = 0
    for t, d in enumerate(ranks):
        j = t.bit_count()
        if j == 0 or d + 1 != j:
            continue
        indices = [i for i in range(len(maps[0])) if t & (1 << i)]
        counts = Counter(tuple(a[i] for i in indices) for a in maps)
        assert len(counts) == q ** j
        assert all(c * q ** j == len(maps) for c in counts.values())
        independent += 1
    return independent


def preimage_histogram(maps, mask):
    """Count actual preimage sets using the image of each individual point."""
    histogram = Counter()
    for a in maps:
        preimage = sum(1 << i for i, y in enumerate(a) if mask & (1 << y))
        histogram[preimage] += 1
    return histogram


def check_moments(hist, q, k, ranks, strata, denominator):
    # From each preimage, enumerate the source sets whose entire image is in B.
    contained = [0] * len(ranks)
    for preimage, multiplicity in hist.items():
        for t in submasks(preimage):
            contained[t] += multiplicity
    assert contained[0] == denominator
    for t, count in enumerate(contained[1:], start=1):
        e = ranks[t] + 1
        assert count * q ** e <= denominator * k ** e
        if t.bit_count() == e or k == 1:
            assert count * q ** e == denominator * k ** e

    for x, rank_counts in enumerate(strata):
        n = x.bit_count()
        # H counts source points with multiplicity even for the constant maps.
        hits = Counter()
        for preimage, multiplicity in hist.items():
            hits[(x & preimage).bit_count()] += multiplicity
        subset_sums = Counter()
        for t in submasks(x):
            subset_sums[t.bit_count()] += contained[t]
        for j in range(n + 2):
            total = sum(weight * comb(h, j) for h, weight in hits.items())
            assert total == subset_sums[j]
            if j > 0:
                difference = total * q ** j - denominator * comb(n, j) * k ** j
                bound = sum(num * k ** (d + 1) * q ** (j - d - 1)
                            for (size, d), num in rank_counts.items()
                            if size == j and d + 1 < j)
                assert abs(difference) <= denominator * bound


def check_space(p, target_dimension):
    points = list(product(range(p), repeat=2))
    maps = list(affine_maps(p, points, target_dimension))
    q = p ** target_dimension
    denominator = len(maps)
    assert denominator == q ** 3
    ranks, strata = source_data(p, points)
    independent = check_assignments(maps, q, ranks)
    checked = set()
    for mask in range(1 << q):
        k = mask.bit_count()
        hist = preimage_histogram(maps, mask)
        # Equal preimage histograms give identical hit counts for every source.
        # Each target mask was still enumerated on every affine map.
        key = k, tuple(sorted(hist.items()))
        if key not in checked:
            check_moments(hist, q, k, ranks, strata, denominator)
            checked.add(key)
    print(f"F_{p}^2 -> F_{p}^{target_dimension}: {denominator} affine maps, "
          f"{independent} independent nonempty sources, {len(ranks) * (1 << q)} "
          f"source/mask pairs, {len(checked)} distinct preimage histograms")
    return points, maps


def check_ternary_triples(points, maps):
    origin = points.index((0, 0))
    line = [origin, points.index((1, 0)), points.index((2, 0))]
    triangle = [origin, points.index((1, 0)), points.index((0, 1))]
    for target, expected in [({0}, (Fraction(1, 9), Fraction(1, 27))),
                             ({0, 1}, (Fraction(2, 9), Fraction(8, 27)))]:
        probabilities = tuple(Fraction(sum(all(a[i] in target for i in rows) for a in maps),
                                       len(maps)) for rows in (line, triangle))
        assert probabilities == expected
        print(f"F_3 target {sorted(target)}: collinear {probabilities[0]}, "
              f"independent {probabilities[1]}")
    print("The dependent triple gives both signs of the full-rank moment error.")


def check_plane_triples(points, maps):
    line = [points.index(t) for t in ((0, 0), (1, 0), (2, 0))]
    triangle = [points.index(t) for t in ((0, 0), (1, 0), (0, 1))]
    square_mask = {(0, 0), (1, 0), (0, 1), (1, 1)}
    line_mask = {(0, 0), (1, 0), (2, 0), (0, 1)}
    for name, mask, line_probability in [
        ("square", square_mask, Fraction(4, 81)),
        ("line and point", line_mask, Fraction(10, 81)),
    ]:
        target = {points.index(y) for y in mask}
        probabilities = tuple(Fraction(sum(all(a[i] in target for i in rows) for a in maps),
                                       len(maps)) for rows in (line, triangle))
        assert probabilities == (line_probability, Fraction(64, 729))
        print(f"Ternary plane {name}: collinear {probabilities[0]}, independent {probabilities[1]}")


def main():
    for p in (2, 3):
        for target_dimension in (0, 1, 2):
            points, maps = check_space(p, target_dimension)
            if (p, target_dimension) == (3, 1):
                check_ternary_triples(points, maps)
            if (p, target_dimension) == (3, 2):
                check_plane_triples(points, maps)
                sizes = Counter(len(set(a)) for a in maps)
                assert sizes == {1: 9, 3: 288, 9: 432}
                print("Ternary plane affine maps by image size 1,3,9: 9,288,432")


if __name__ == "__main__":
    main()
