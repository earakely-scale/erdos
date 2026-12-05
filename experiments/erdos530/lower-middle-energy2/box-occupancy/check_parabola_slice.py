"""Enumerate random affine perturbations of every ternary plane graph."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product


def graphs(profile):
    """All slope and intercept choices, counted once per parameter pair."""
    p = len(profile)
    return [
        {(x, (y + m*x + b) % p) for x, y in enumerate(profile)}
        for m, b in product(range(p), repeat=2)
    ]


def check_all_subsets(p):
    plane = list(product(range(p), repeat=2))
    profiles = list(product(range(p), repeat=p))
    curve_families = [graphs(profile) for profile in profiles]
    for mask in range(1 << len(plane)):
        points = {z for i, z in enumerate(plane) if mask & (1 << i)}
        columns = Counter(x for x, _ in points)
        mean = Fraction(len(points), p)
        variance = Fraction(sum(j * (p - j) for j in columns.values()), p**2)
        assert variance <= Fraction(p, 4)
        for curves in curve_families:
            sizes = [len(points & curve) for curve in curves]
            assert Fraction(sum(sizes), p**2) == mean
            assert Fraction(sum(h*h for h in sizes), p**2) - mean**2 == variance
    print(f"F_{p}: exact mean and variance for all {2**len(plane)} subsets, "
          f"{len(profiles)} profiles and {p**2} slope/intercept pairs")


def check_parabolas(p):
    """Check uniqueness of all unordered pair sums, allowing repetitions."""
    for curve in graphs(tuple(x*x % p for x in range(p))):
        sums = {((x + u) % p, (y + v) % p)
                for (x, y), (u, v) in combinations_with_replacement(curve, 2)}
        assert len(sums) == p * (p + 1) // 2
    print(f"F_{p}: all {p**2} quadratic graphs are Sidon")


def check_triangle():
    p = 3
    points = {(x, y) for x, y in product(range(p), repeat=2) if x + y <= 2}
    histogram = Counter(len(points & curve) for curve in graphs((0, 1, 1)))
    mean = Fraction(sum(h*n for h, n in histogram.items()), p**2)
    variance = sum((h - mean)**2 * n for h, n in histogram.items()) / p**2
    assert histogram == {1: 2, 2: 5, 3: 2}
    assert mean == 2 and variance == Fraction(4, 9)
    print(f"Ternary triangle: counts {dict(sorted(histogram.items()))}, "
          f"mean {mean}, variance {variance}")


def check_projected_triangle():
    """Check the conditional variance and integer representatives for every triple."""
    p = 3
    rows = [(x, y) for x, y in product(range(p), repeat=2) if x + y <= 2]
    curves = graphs(tuple(x*x % p for x in range(p)))
    center = Fraction(1, 2)
    histogram = Counter()
    variance_sum = Fraction()
    occupancy_error_sum = Fraction()
    for a, b, c, d in product(range(p), repeat=4):
        labels = {x + 16*y: ((a*x + b*y) % p, (c*x + d*y) % p) for x, y in rows}
        representatives = {}
        for n, point in labels.items():
            representatives.setdefault(point, n)
        image = set(representatives)
        occupied = Fraction(len(image), p**2)
        occupancy_error_sum += (occupied - center)**2
        sizes = []
        for curve in curves:
            section = image & curve
            source = [representatives[z] for z in section]
            assert len(source) == len(set(source)) == len(section)
            assert {labels[n] for n in source} == section
            sums = {u + v for u, v in combinations_with_replacement(source, 2)}
            assert len(sums) == len(source) * (len(source) + 1) // 2
            sizes.append(Fraction(len(section), p))
            histogram[len(section)] += 1
        assert sum(sizes) / len(curves) == occupied
        variance_sum += sum((s - occupied)**2 for s in sizes) / len(curves)

    maps = p**4
    triples = maps * len(curves)
    assert sum(histogram.values()) == triples == 729
    assert histogram == {0: 84, 1: 237, 2: 306, 3: 102}
    slice_error = sum(k * (Fraction(h, p) - center)**2 for h, k in histogram.items()) / triples
    occupancy_error = occupancy_error_sum / maps
    variance = variance_sum / maps
    assert slice_error - occupancy_error == variance == Fraction(362, 6561) < Fraction(1, 4*p)
    print(f"All {triples} ternary triangle triples give counts {dict(sorted(histogram.items()))}")
    print(f"At center {center}, slice error {slice_error}, occupancy error {occupancy_error}, "
          f"mean conditional variance {variance}. All integer lifts are bijective and Sidon.")


if __name__ == "__main__":
    check_all_subsets(2)
    check_all_subsets(3)
    check_triangle()
    check_projected_triangle()
    for prime in (3, 5, 7):
        check_parabolas(prime)
