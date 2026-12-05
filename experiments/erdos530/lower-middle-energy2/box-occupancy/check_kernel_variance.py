"""Enumerate linear maps and compare their collision moments with source-line weights."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product


def linear_maps(p, points, target_dimension):
    """Return the image of every point under every matrix, including singular matrices."""
    source_dimension = len(points[0])
    forms = list(product(range(p), repeat=source_dimension))
    matrices = product(forms, repeat=target_dimension)
    return [
        [tuple(sum(a * x for a, x in zip(row, v)) % p for row in matrix) for v in points]
        for matrix in matrices
    ]


def source_lines(p, vectors):
    """Normalize each nonzero vector at its first nonzero coordinate."""
    lines = defaultdict(list)
    for index, v in enumerate(vectors):
        pivot = next(x for x in v if x)
        scalar = pow(pivot, -1, p)
        lines[tuple(scalar * x % p for x in v)].append(index)
    return list(lines.values())


def check_moments(weights, lines, counts, q):
    total = sum(weights)
    line_squares = sum(sum(weights[i] for i in line) ** 2 for line in lines)
    max_support = max((sum(weights[i] != 0 for i in line) for line in lines), default=0)
    assert line_squares <= max_support * sum(w * w for w in weights)
    assert q * sum(counts) == len(counts) * total
    assert sum((q * count - total) ** 2 for count in counts) == len(counts) * (q - 1) * line_squares


def exact_moments(values):
    mean = Fraction(sum(values), len(values))
    return mean, sum((value - mean) ** 2 for value in values) / len(values)


def check_indicators(vectors, images, p, q):
    indicators = [[image[i + 1] == image[0] for image in images] for i in range(len(vectors))]
    for i, x in enumerate(vectors):
        for j, y in enumerate(vectors):
            collinear = all((x[a] * y[b] - x[b] * y[a]) % p == 0
                            for a, b in combinations(range(len(x)), 2))
            joint = sum(left and right for left, right in zip(indicators[i], indicators[j]))
            if collinear:
                assert indicators[i] == indicators[j]
                assert q * joint == len(images)
            else:
                assert q * q * joint == len(images)


def check_space(p, dimension):
    points = list(product(range(p), repeat=dimension))
    zero, *vectors = points
    lines = source_lines(p, vectors)
    vector_index = {v: i for i, v in enumerate(vectors)}
    difference_index = {
        (i, j): vector_index[tuple((a - b) % p for a, b in zip(points[i], points[j]))]
        for i, j in permutations(range(len(points)), 2)
    }
    # Exhaust every assignment of -1, 0 and 1, so zero-weight supports and
    # cancellation within a line are checked independently of pair multiplicities.
    signed = list(product((-1, 0, 1), repeat=len(vectors)))
    subsets = [s for k in range(len(points) + 1) for s in combinations(range(len(points)), k)]
    for target_dimension in (0, 1, 2):
        q = p ** target_dimension
        images = linear_maps(p, points, target_dimension)
        check_indicators(vectors, images, p, q)
        kernels = [[i for i, y in enumerate(image[1:]) if y == image[0]] for image in images]
        for weights in signed:
            counts = [sum(weights[i] for i in kernel) for kernel in kernels]
            check_moments(weights, lines, counts, q)

        if p == 3 and dimension == 2:
            five_weights = {(1, 0): 2, (2, 0): -1, (0, 1): 3, (0, 2): 1, (1, 1): -2}
            weights = [five_weights.get(v, 0) for v in vectors]
            counts = [sum(weights[i] for i in kernel) for kernel in kernels]
            check_moments(weights, lines, counts, q)
            mean, variance = exact_moments(counts)
            assert (mean, variance) == {
                1: (3, 0), 3: (1, Fraction(14, 3)), 9: (Fraction(1, 3), Fraction(56, 27)),
            }[q]
            print(f"  five signed weights, q={q}: mean {mean}, variance {variance}")

        for sample in subsets:
            reps = Counter(difference_index[i, j] for i, j in permutations(sample, 2))
            weights = [reps[i] for i in range(len(vectors))]
            assert sum(weights) == len(sample) * (len(sample) - 1)
            counts = []
            for image, kernel in zip(images, kernels):
                fibres = Counter(image[i] for i in sample)
                count = sum(size * (size - 1) for size in fibres.values())
                assert count == sum(weights[i] for i in kernel)
                counts.append(count)
            check_moments(weights, lines, counts, q)
            if p == 3 and dimension == 2 and {points[i] for i in sample} == {zero, (0, 1), (1, 0)}:
                mean, variance = exact_moments(counts)
                assert (mean, variance) == {
                    1: (6, 0), 3: (2, Fraction(8, 3)), 9: (Fraction(2, 3), Fraction(32, 27)),
                }[q]
                print(f"  ternary triangle, q={q}: mean {mean}, variance {variance}")
        print(f"F_{p}^{dimension} -> F_{p}^{target_dimension}: {len(images)} maps, "
              f"{len(signed)} signed weights, {len(subsets)} samples")


if __name__ == "__main__":
    for prime, source_dimension in ((2, 0), (2, 2), (2, 3), (3, 2), (5, 1)):
        check_space(prime, source_dimension)
