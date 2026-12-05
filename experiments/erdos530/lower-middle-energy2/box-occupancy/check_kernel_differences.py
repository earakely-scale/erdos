"""Check the Sidon fibre bounds on every subset and linear map of F_2² and F_3²."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product


def mask_of(values):
    """Represent a set of numbered plane points by its bit mask."""
    return sum(1 << value for value in set(values))


def submasks(mask):
    """All subsets, including the empty one."""
    current = mask
    while current:
        yield current
        current = (current - 1) & mask
    yield 0


def check_plane(p):
    points = list(product(range(p), repeat=2))
    q = len(points)
    full = (1 << q) - 1
    subsets = range(full + 1)
    members = [[i for i in range(q) if mask & (1 << i)] for mask in subsets]

    def point_id(x, y):
        return (x % p) * p + y % p

    def sum_id(i, j):
        x, y = points[i]
        u, v = points[j]
        return point_id(x + u, y + v)

    def difference_id(i, j):
        x, y = points[i]
        u, v = points[j]
        return point_id(x - u, y - v)

    def is_sidon(indices):
        pair_sums = [sum_id(i, j) for i, j in combinations_with_replacement(indices, 2)]
        return len(pair_sums) == len(set(pair_sums))

    differences = [mask_of(difference_id(i, j) for i, j in permutations(rows, 2))
                   for rows in members]
    sidon = [is_sidon(rows) for rows in members]
    max_sidon = [max(s.bit_count() for s in submasks(a) if sidon[s]) for a in subsets]
    budget_totals = [0 for _ in subsets]
    excess_totals = [0 for _ in subsets]
    full_budget_histogram = Counter()
    sidon_tests = 0
    template_tests = 0

    for a, b, c, d in product(range(p), repeat=4):
        image = [point_id(a * x + b * y, c * x + d * y) for x, y in points]
        kernel = mask_of(i for i in range(q) if image[i] == 0)
        image_masks = [mask_of(image[i] for i in rows) for rows in members]
        preimages = [mask_of(i for i in range(q) if t & (1 << image[i])) for t in subsets]

        # For each Sidon set count ordered colliding pairs directly from the fibres.
        ordered_pairs = {}
        for s in subsets:
            if sidon[s]:
                sizes = Counter(image[i] for i in members[s])
                ordered_pairs[s] = sum(k * (k - 1) for k in sizes.values())

        for source in subsets:
            budget = (differences[source] & kernel).bit_count()
            budget_totals[source] += budget
            for s in submasks(source):
                if sidon[s]:
                    excess = s.bit_count() - image_masks[s].bit_count()
                    assert 2 * excess <= ordered_pairs[s] <= budget
                    sidon_tests += 1
            # Every target has the same preimage as its intersection with the image.
            greatest_excess = 0
            for t in submasks(image_masks[source]):
                best = max_sidon[source & preimages[t]]
                assert best <= t.bit_count() + budget // 2
                greatest_excess = max(greatest_excess, best - t.bit_count())
                template_tests += 1
            excess_totals[source] += greatest_excess
        full_budget_histogram[(differences[full] & kernel).bit_count()] += 1

    for source in subsets:
        assert Fraction(budget_totals[source], q * q) == Fraction(differences[source].bit_count(), q)
        assert Fraction(excess_totals[source], q * q) <= Fraction(differences[source].bit_count(), 2 * q)

    if p == 2:
        assert max_sidon[full] == 1
    if p == 3:
        assert full_budget_histogram == {0: 48, 2: 32, 8: 1}
        assert Fraction(budget_totals[full], q * q) == Fraction(8, 9)
        assert Fraction(excess_totals[full], q * q) == Fraction(34, 81)
        triangle = mask_of([point_id(0, 0), point_id(0, 1), point_id(1, 0)])
        two_columns = mask_of(i for i, (x, _) in enumerate(points) if x in {0, 1})
        vertical_kernel = mask_of(i for i, (x, _) in enumerate(points) if x == 0)
        assert (vertical_kernel & differences[full]).bit_count() == 2
        assert sidon[triangle] and triangle.bit_count() == max_sidon[two_columns] == 3

    print(f"F_{p}²: {q * q} maps, {len(subsets)} sources, {sidon_tests} Sidon subset checks, "
          f"{template_tests} occupied-template checks")
    print(f"  full-plane kernel counts {dict(sorted(full_budget_histogram.items()))}, "
          f"mean {Fraction(budget_totals[full], q * q)}, "
          f"mean maximum excess {Fraction(excess_totals[full], q * q)}")


if __name__ == "__main__":
    check_plane(2)
    check_plane(3)
