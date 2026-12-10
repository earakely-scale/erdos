"""Exact checks for the occupancy and full-row estimates in NOTES.md."""

from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, pairwise
from math import comb


def occupancy_minimum(n, probability):
    v = (n - 1) * probability
    k = v.numerator // v.denominator + 1
    return n * probability * (2 * k - v) / (k * (k + 1))


def check_moment_bound():
    """Enumerate the vertices of the finite one-cell moment problem."""
    cases = 0
    for n in range(2, 11):
        for numerator in range(13):
            probability = Q(numerator, 12)
            mean = n * probability
            v = (n - 1) * probability
            second = mean * (v + 1)
            k = v.numerator // v.denominator + 1
            bound = occupancy_minimum(n, probability)
            pk = mean * (k - v) / k
            pk1 = mean * (v + 1 - k) / (k + 1)
            assert min(1 - pk - pk1, pk, pk1) >= 0
            assert k * pk + (k + 1) * pk1 == mean
            assert k**2 * pk + (k + 1) ** 2 * pk1 == second
            assert k < n or pk1 == 0
            assert pk + pk1 == bound

            # Normalization and two moments give three linear constraints.
            # Each vertex is supported on at most three integers in [0,n].
            values = []
            for r, s, t in combinations(range(n + 1), 3):
                def weight(a, b, c):
                    return (second - (b + c) * mean + b * c) / ((a - b) * (a - c))

                weights = (weight(r, s, t), weight(s, r, t), weight(t, r, s))
                if min(weights) >= 0:
                    values.append(sum(w for i, w in zip((r, s, t), weights) if i > 0))
            assert min(values) == bound
            cases += 1

    for k in range(1, 60):
        best_squared = Q(16 * k, 27 * (k + 1) ** 2)
        assert Q(4, 27) - best_squared == Q(4 * (k - 1) ** 2, 27 * (k + 1) ** 2)
        for x in [Q(k - 1) + Q(i, 12) for i in range(13)]:
            assert 32 * k**3 - 27 * x * (2 * k - x) ** 2 == (2 * k - 3 * x) ** 2 * (8 * k - 3 * x)
    mu = Q(2, 3)
    p2 = mu**2 / 2
    p1 = mu - 2 * p2
    assert (1 - p1 - p2, p1, p2) == (Q(5, 9), Q(2, 9), Q(2, 9))
    assert (p1 + p2) ** 2 * Q(3, 4) == Q(4, 27)
    print(f'{cases} finite moment problems match their independently enumerated minima.')
    print('Optimal pair-moment coefficient squared = 4/27. Optimal occupied fraction = 4/9.')


def is_sidon(points, modulus=None):
    sums = [a + b for a, b in combinations_with_replacement(points, 2)]
    if modulus is not None:
        sums = [s % modulus for s in sums]
    return len(sums) == len(set(sums))


def check_unequal_arcs():
    for modulus, labels in ((7, (0, 1, 3)), (13, (0, 1, 3, 9))):
        s = len(labels)
        assert is_sidon(labels, modulus)
        lengths = [Q(i + 1, 2 * modulus * s) for i in range(s)]
        difference_arcs = []
        for i, a in enumerate(labels):
            for j, b in enumerate(labels):
                if i != j:
                    center = Q((a - b) % modulus, modulus)
                    difference_arcs.append((center - lengths[j], center + lengths[i]))
        for (_, right), (left, _) in pairwise(sorted(difference_arcs)):
            assert right <= left
        assert all(0 <= left < right <= 1 for left, right in difference_arcs)
        total_length = sum(right - left for left, right in difference_arcs)
        assert total_length == 2 * (s - 1) * sum(lengths) <= 1
        for n in (9, 31, 83, 257):
            alpha = Q(n - 1, n)
            bounds = [occupancy_minimum(n, length) for length in lengths]
            for bound, length in zip(bounds, lengths):
                assert alpha * bound**2 <= Q(8, 27) * n * length
            assert alpha * (s - 1) * sum(bounds) ** 2 <= Q(4, 27) * n * s
    print('Unequal Singer arcs pass difference packing and the all-load bound in eight cases.')


def check_affine_example(points):
    """Enumerate Park's maps, including zero slopes, and extract actual Sidon subsets."""
    prime, modulus = 59, 7
    template = (0, 1, 3)
    assert is_sidon(template, modulus)
    assert len({a % prime for a in points}) == len(points)
    width = prime // (2 * modulus)
    hits = pairs = surplus = occupied = pulls = 0
    for slope in range(prime):
        for shift in range(prime):
            cells = [[] for _ in range(modulus)]
            for a in points:
                y = (slope * a + shift) % prime
                if y < width * modulus:
                    cells[y % modulus].append(a)
            for cell in cells:
                r = len(cell)
                hits += r
                pairs += comb(r, 2)
                surplus += comb(r - 1, 2) if r else 0
                occupied += bool(r)
            for shift_d in range(modulus):
                chosen_cells = [cells[(t + shift_d) % modulus] for t in template]
                selected = [cell[0] for cell in chosen_cells if cell]
                assert is_sidon(selected)
                pulls += len(selected)
    label_samples = prime**2 * modulus
    p = Q(width, prime)
    assert Q(hits, label_samples) == len(points) * p
    assert Q(pairs, label_samples) == comb(len(points), 2) * p**2
    assert occupied == hits - pairs + surplus
    assert pulls == len(template) * occupied
    return Q(surplus, label_samples)


def triple_integral(j, p):
    """Integrate over slope t, then use circular gaps for the common shift."""
    cuts = {Q(0), Q(1)}
    for step in (1, j - 1, j):
        for start in range(step + 1):
            for offset in (0, p, 1 - p):
                t = Q(start + offset, step)
                if 0 < t < 1:
                    cuts.add(t)
    answer = Q(0)
    for left, right in pairwise(sorted(cuts)):
        t = (left + right) / 2
        x, y = sorted((t, j * t % 1))
        uncovered = sum(max(0, gap - (1 - p)) for gap in (x, y - x, 1 - y))
        answer += (right - left) * uncovered
    return answer


def check_triples():
    for numerator in range(121):
        p = Q(numerator, 120)
        assert triple_integral(2, p) == p**2 / 2 + 2 * max(0, p - Q(1, 2)) ** 2
        small = min(p, 1 - p)
        t3 = small**2 / 3 + Q(3, 2) * max(0, small - Q(1, 3)) ** 2
        if p > Q(1, 2):
            t3 = 1 - 3 * p + 3 * p**2 - t3
        assert triple_integral(3, p) == t3
    for p in (Q(1, 5), Q(1, 3), Q(2, 5), Q(1, 2), Q(5, 6)):
        for j in (7, 17, 31):
            assert abs(triple_integral(j, p) - p**3) <= 2 * p / j
    print('Exact gap integrals match both triple laws at 121 widths, including all breakpoints.')


def spacing_cap(h):
    p = Q(1, 2) / h
    if h <= 1:
        return p**2 / 2 + 2 * (p - Q(1, 2)) ** 2
    if h <= Q(3, 2):
        return p**2 / 3 + Q(3, 2) * (p - Q(1, 3)) ** 2
    return p**3


def check_spacing():
    # Each difference polynomial has degree at most six. Seven rational
    # evaluations identify it exactly with its displayed coefficient vector.
    coefficients = (
        (2456, 18824, 50304, 63728, 53152, 23232, 0),
        (0, 69696, 681120, 2085392, 2624016, 1264344, 114424),
        (14303, 142344, 476748, 734976, 576336, 224128, 34368),
    )
    for branch, row in enumerate(coefficients):
        assert min(row) >= 0
        for z in range(7):
            if branch == 0:
                h = Q(1 + 2 * z, 2 + 2 * z)
                clearing = (2 + 2 * z) ** 6 * 24 * h**3
            elif branch == 1:
                h = Q(2 + 3 * z, 2 + 2 * z)
                clearing = (2 + 2 * z) ** 6 * 648 * h**3
            else:
                h = Q(3 + 2 * z, 2)
                clearing = 2**6 * 24 * h**6
            tau = spacing_cap(h)
            a = Q(1, 2) - h * tau / 3
            d = Q(1, 8) - h**2 * tau / 3
            assert a > 0 and d > 0
            assert clearing * (1331 * d - 1152 * a**3) == sum(c * z**i for i, c in enumerate(row))

    h = Q(1)
    a = Q(1, 2) - h * spacing_cap(h) / 3
    d = Q(1, 8) - h**2 * spacing_cap(h) / 3
    assert (a / (3 * d), 4 * a**3 / (27 * d)) == (Q(11, 6), Q(1331, 7776))
    assert Q(1331, 7776) > Q(4, 27)
    print('Three nonnegative polynomial certificates cover all spacings h >= 1/2.')
    print('Optimal full-row certificate squared = 1331/7776 at spacing 1 and load 11/6.')


if __name__ == '__main__':
    check_moment_bound()
    check_unequal_arcs()
    interval = check_affine_example(range(9))
    sparse = check_affine_example((0, 1, 4, 6, 11, 17, 23, 29, 41))
    assert interval != sparse
    print(f'Exhaustive finite affine checks give mean surplus per label {interval} and {sparse}.')
    check_triples()
    check_spacing()
