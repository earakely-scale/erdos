"""Exact checks for Poisson mean occupancy and the augmented digit-level bound."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def affine_dimension(points, subset, p):
    """Affine dimension of a nonempty subset of distinct points in the plane."""
    if len(subset) == 1:
        return 0
    x, y = points[subset[0]]
    u, v = points[subset[1]]
    for index in subset[2:]:
        a, b = points[index]
        if ((u - x) * (b - y) - (v - y) * (a - x)) % p:
            return 2
    return 1


def tagged_mean(first, second, p):
    """Count occupied cells directly for every two-by-three matrix over F_p."""
    tagged = [(t, x, y) for t, sample in enumerate((first, second)) for x, y in sample]
    total = 0
    for a, b, c, d, e, f in product(range(p), repeat=6):
        image = {((a*t + b*x + c*y) % p, (d*t + e*x + f*y) % p) for t, x, y in tagged}
        total += len(image)
    return Fraction(total, p**6)


def check_collisions():
    p = 3
    points = [(x, y) for x, y in product(range(p), repeat=2) if x + y <= 2]
    by_order = [list(combinations(range(len(points)), j)) for j in range(1, len(points) + 1)]
    hits = Counter()
    occupancy = Counter()
    for a, b, c, d in product(range(p), repeat=4):
        labels = [((a*x + b*y) % p, (c*x + d*y) % p) for x, y in points]
        occupied = len(set(labels))
        occupancy[occupied] += 1
        partial_sum = 0
        for j, subsets in enumerate(by_order, start=1):
            count = 0
            for subset in subsets:
                if all(labels[i] == labels[subset[0]] for i in subset[1:]):
                    hits[subset] += 1
                    count += 1
            sign = (-1)**(j + 1)
            partial_sum += sign * count
            assert sign * (partial_sum - occupied) >= 0
        assert partial_sum == occupied

    maps = sum(occupancy.values())
    assert maps == p**4
    for subsets in by_order:
        for subset in subsets:
            dimension = affine_dimension(points, subset, p)
            assert hits[subset] * p**(2 * dimension) == maps
    triple_ranks = Counter(affine_dimension(points, subset, p) for subset in by_order[2])
    assert triple_ranks == {1: 3, 2: 17}
    totals = tuple(sum(hits[subset] for subset in subsets) for subsets in by_order)
    assert totals == (486, 135, 44, 15, 6, 1)
    assert occupancy == {1: 1, 3: 32, 6: 48}
    occupied_total = sum(size * count for size, count in occupancy.items())
    assert sum((-1)**i * total for i, total in enumerate(totals)) == occupied_total
    mean = Fraction(occupied_total, maps)
    assert mean == Fraction(385, 81)
    print(f"{maps} maps, {sum(map(len, by_order))} nonempty subsets, "
          f"triple counts by affine dimension {dict(sorted(triple_ranks.items()))}")
    print(f"Collision totals {totals}, mean occupied cells {mean}")

    second_moment = Fraction(sum(size**2 * count for size, count in occupancy.items()), maps)
    repeated_mean = tagged_mean(points, points, p)
    assert second_moment == Fraction(2017, 81)
    assert repeated_mean == 2 * mean - second_moment / p**2 == Fraction(4913, 729)
    q = p**2
    squared_empty_total = sum((q - size)**2 * count for size, count in occupancy.items())
    mean_sq_empty = Fraction(squared_empty_total, maps * q**2)
    assert mean_sq_empty == 1 - repeated_mean / q == Fraction(1648, 6561)
    assert tagged_mean(points, (), p) == mean == tagged_mean((), points, p)
    triangle = [(0, 0), (1, 0), (0, 1)]
    line = [(0, 0), (1, 0), (2, 0)]
    mixed_mean = tagged_mean(triangle, line, p)
    assert mixed_mean == Fraction(3361, 729)
    print(f"Second moment on {maps} maps {second_moment}, tagged mean on {p**6} maps {repeated_mean}")
    print(f"Mean squared empty fraction {mean_sq_empty}")
    print(f"Tagged mean for the overlapping triangle and line {mixed_mean}")


def check_prime_window_sample():
    """Mean over all plane maps on the 8-by-6-by-3 digit sample over F_11."""
    p = 11
    points = list(product(range(8), range(6), range(3)))
    assert len(points) == 12**2 and Fraction(17, 20) <= Fraction(p, 12) <= Fraction(15, 16)
    # Scaling either output coordinate by a nonzero scalar preserves image size.
    # Represent each nonzero row by its multiple with first nonzero entry one.
    rows = [([0] * len(points), 1)]
    for a, b, c in product(range(p), repeat=3):
        if next((v for v in (a, b, c) if v), 0) == 1:
            rows.append(([(a*x + b*y + c*z) % p for x, y, z in points], p - 1))
    maps = sum(weight for _, weight in rows)**2
    assert maps == p**6
    total = sum(wx * wy * len(set(zip(xs, ys))) for xs, wx in rows for ys, wy in rows)
    mean = Fraction(total, maps)
    bound = Fraction(253, 400) * p * 12
    witness = len({((x + z) % p, (y + 5*z) % p) for x, y, z in points})
    assert bound == Fraction(8349, 100) < mean == Fraction(154295641, 1771561)
    assert bound < witness == 100
    print(f"F_11 digit sample: {maps} maps, mean {mean}, witness {witness}, threshold {bound}")


def sixth_order_bound(x):
    return sum((-1)**(j + 1) * x**(1 - 2*j) / factorial(j) for j in range(1, 7))


def interval_coefficients(left, right, target):
    """Bernstein coefficients of x^11 (F_6(x) - target) on [left, right]."""
    terms = {12 - 2*j: Fraction((-1)**(j + 1), factorial(j)) for j in range(1, 7)}
    terms[11] = -target
    coefficients = [Fraction(0) for _ in range(12)]
    # Substitute x = left*(1-t) + right*t. Multiply each degree-e term
    # by ((1-t) + t)^(11-e), then collect t^k (1-t)^(11-k).
    for e, weight in terms.items():
        for i in range(e + 1):
            part = weight * comb(e, i) * left**(e - i) * right**i
            for h in range(11 - e + 1):
                coefficients[i + h] += part * comb(11 - e, h)
    return [value / comb(11, k) for k, value in enumerate(coefficients)]


def check_interval():
    left, right = Fraction(17, 20), Fraction(15, 16)
    target = Fraction(127, 200)
    margins = [sixth_order_bound(x) - target for x in (left, right)]
    assert margins == [Fraction(39119601339481, 61689413353739400),
                       Fraction(4986599921467, 3113912109375000)]
    coefficients = interval_coefficients(left, right, target)
    assert coefficients[0] == left**11 * margins[0]
    assert coefficients[-1] == right**11 * margins[-1]
    assert min(coefficients) == Fraction(39119601339481, 368640000000000000) > 0
    prime_slack = Fraction(457, 500) * right - left
    assert prime_slack == Fraction(11, 1600)
    after_error = target - Fraction(1, 400)
    squared_margin = after_error**2 - Fraction(63, 100)**2 * Fraction(257, 256)
    assert squared_margin == Fraction(4111, 2560000) > 0
    print(f"Endpoint margins over {target} are {margins[0]} and {margins[1]}")
    print(f"Least of the 12 Bernstein coefficients is {min(coefficients)}")
    print(f"Prime-window slack {prime_slack}, squared augmentation margin {squared_margin}")


if __name__ == "__main__":
    check_collisions()
    check_interval()
    check_prime_window_sample()
