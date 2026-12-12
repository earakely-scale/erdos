"""Exact checks for triple hits and the three-moment occupation bound."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]


def triple_probability(left_gap, right_gap, width):
    """Probability of a hit in one specified arc, using primitive adjacent gaps."""
    divisor = gcd(left_gap, right_gap)
    x = width * (left_gap // divisor)
    y = width * (right_gap // divisor)
    s, t = x % 1, y % 1
    if s + t <= 1:
        correction = s * t * (1 - s - t)
    else:
        correction = -(1 - s) * (1 - t) * (s + t - 1)
    return width**3 * (1 + correction / (x * y * (x + y)))


def check_triples(geometry, pair_method):
    # The earlier collision integral sums over all m cells.
    comparisons = 0
    for diameter in range(2, 23):
        for middle in range(1, diameter):
            for m in (1, 2, 3, 5, 7):
                width = F(1, 2 * m)
                value = triple_probability(middle, diameter - middle, width)
                assert value == geometry["collision"](middle, diameter, m) / m
                primitive_diameter = diameter // gcd(diameter, middle)
                upper = width**3 + width**2 / primitive_diameter
                assert F(25, 27) * width**3 <= value <= upper
                comparisons += 1

    # This second integral uses circular gaps and allows widths above a half.
    for endpoint in range(2, 10):
        for i in range(1, 16):
            width = F(i, 15)
            value = triple_probability(1, endpoint - 1, width)
            assert value == pair_method["triple_integral"](endpoint, width)
            comparisons += 1

    width = F(1, 6)
    assert triple_probability(3, 4, width) == F(13, 3024)
    assert triple_probability(1, 1, F(3, 5)) == F(25, 27) * F(3, 5)**3
    # Approach the sharp coefficient along actual Singer moduli.
    ratios = []
    for prime_power in (8, 32, 128, 512):
        m = prime_power**2 + prime_power + 1
        gap = 6 * m // 5
        width = F(1, 2 * m)
        ratios.append(triple_probability(gap, gap + 1, width) / width**3)
    assert all(F(25, 27) < b < a for a, b in zip(ratios, ratios[1:]))
    assert ratios[-1] - F(25, 27) < F(1, 10**10)
    print(f"{comparisons} exact triple integrals agree. Sharp ratio 25/27, P(0,3,7; h=1/6)=13/3024.")


def minimum_occupation(n, moments):
    """Finite three-moment minimum via the r(n-r) weighted law."""
    _, mean, second, third = moments
    weight = n * mean - second
    if weight == 0:
        return mean / n
    center = (n * second - third) / weight
    k = min(n - 2, center // 1)
    interpolated = (k + 1 - center) / k + (center - k) / (k + 1)
    return (mean + weight * interpolated) / n


def vertex_minimum(n, moments):
    """Independent check by enumerating all four-point supports of the moment LP."""
    candidates = []
    _, first, second, third = moments
    for support in combinations(range(n + 1), 4):
        weights = []
        for point in support:
            a, b, c = (x for x in support if x != point)
            # Expected Lagrange basis polynomial for the atom at point.
            numerator = third - (a + b + c) * second + (a * b + a * c + b * c) * first - a * b * c
            weights.append(numerator / ((point - a) * (point - b) * (point - c)))
        if min(weights) >= 0:
            candidates.append(sum(w for x, w in zip(support, weights) if x > 0))
    return min(candidates)


def moments_of(weights):
    total = sum(weights)
    return [F(sum(w * x**degree for x, w in enumerate(weights)), total) for degree in range(4)]


def check_moment_laws():
    cases = 0
    for n in range(3, 10):
        laws = [
            [comb(n, i) * j**i * (6 - j)**(n - i) for i in range(n + 1)]
            for j in range(7)
        ]
        # Test atoms at each endpoint of the tilted interval and laws with holes.
        laws.extend([[int(x == i) for x in range(n + 1)] for i in range(n + 1)])
        laws.extend([[(x * x + j * x + 2) % 7 for x in range(n + 1)] for j in range(7)])
        for law in laws:
            moments = moments_of(law)
            assert minimum_occupation(n, moments) == vertex_minimum(n, moments)
            total = sum(law)
            triples, quads = (
                F(sum(w * comb(x, degree) for x, w in enumerate(law)), total)
                for degree in (3, 4)
            )
            if triples:
                pairs = (moments[2] - moments[1]) / 2
                occupied = F(total - law[0], total)
                surplus = occupied - moments[1] + pairs
                assert surplus >= 3 * triples**2 / (3 * triples + 4 * quads)
            cases += 1
    print(f"{cases} three-moment minima agree with exhaustive rational vertex enumeration.")


def check_integer_inputs(geometry, pair_method):
    inputs = (tuple(range(4)), (0, 3, 7, 11), tuple(range(8)), (0, 1, 3, 7, 15, 31))
    for points in inputs:
        n = len(points)
        for m in (1, 2, 3, 6, 9):
            width = F(1, 2 * m)
            mean = n * width
            pairs = comb(n, 2) * width**2
            triples = sum(
                triple_probability(b - a, c - b, width) for a, b, c in combinations(points, 3)
            )
            independent = comb(n, 3) * width**3
            assert triples >= F(25, 27) * independent
            assert max(0, triples - independent)**2 <= 2 * comb(n, 2) * comb(n, 3) * width**4
            moments = (F(1), mean, mean + 2 * pairs, mean + 6 * pairs + 6 * triples)
            minimum = minimum_occupation(n, moments)
            pair_bound = pair_method["occupancy_minimum"](n, width)
            actual = geometry["occupied_exact"](points, m) / m
            assert pair_bound <= minimum <= actual
            assert minimum == vertex_minimum(n, moments)
            assert minimum - pair_bound <= (moments[3] / 2 + mean) / n
            if (n - 1) * width <= 1:
                assert minimum == mean - pairs + 3 * triples / n
            if m == 3 and n == 4:
                print(f"A={points}, m=3: pair={pair_bound}, three={minimum}, actual={actual}.")


def check_interval_and_constants():
    for n in range(4, 31):
        width = F(2, 3 * n)
        triples = sum(
            triple_probability(b - a, c - b, width) for a, b, c in combinations(range(n), 3)
        )
        divisor_sum = 0
        for q in range(2, n):
            totient = sum(gcd(i, q) == 1 for i in range(1, q))
            divisor_sum += F(totient, q) * sum(n - d for d in range(q, n, q))
        assert triples == width**2 * divisor_sum

    load = F(2, 3)
    triple_floor = F(25, 27) * load**3 / 6
    assert triple_floor == F(100, 2187)
    # The factor 1/sqrt(6) comes from sqrt(2 * C(n,2) * C(n,3))/n^(5/2).
    fraction_squared = 9 * F(3, 4) * load**4 / 6
    assert fraction_squared == F(2, 9) < F(1, 4)
    conditional = F(2, 9) + 3 * triple_floor / 8  # coefficient in units of sqrt(3)
    assert conditional == F(349, 1458)
    assert 3 * conditional**2 > F(4, 27)
    # The square factor proves the full deficit bound, including both endpoints.
    for z in (F(0), F(1, 17), F(1, 6), F(1, 2)):
        assert F(2, 27) - z * (1 - 2 * z)**2 == (1 - 6 * z)**2 * (2 - 3 * z) / 27
    print("Critical load: triple floor 100/2187, bonus upper bound squared 2/9.")
    print("Under fourth/third <= 1/4 the coefficient is at least 349*sqrt(3)/1458.")


if __name__ == "__main__":
    geometry = run_path(str(EXPERIMENTS / "beyond2" / "triples.py"))
    pair_method = run_path(str(EXPERIMENTS / "lower-method" / "check.py"))
    check_triples(geometry, pair_method)
    check_moment_laws()
    check_integer_inputs(geometry, pair_method)
    check_interval_and_constants()
