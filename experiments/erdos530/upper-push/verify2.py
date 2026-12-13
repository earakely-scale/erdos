#!/usr/bin/env python3
"""Exact checks for VERIFY2.md. Run with python3 -B verify2.py."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, factorial, isqrt


def marginal_coefficient(q):
    """Twice the integrated threshold bound, plus the endpoint contribution."""
    h = q * (1 - q)
    # Simpson's rule is exact for the quadratic in u on [0,h].
    midpoint_height = ((1 + q) / 2) ** 2
    endpoint_height = q**2
    return h * (1 + 4 * midpoint_height + endpoint_height) / 3 + (q - h) * endpoint_height


def check_integral():
    # Both sides of each identity are polynomials in q of degree at most four.
    for i in range(5):
        q = Fraction(i, 4)
        d = marginal_coefficient(q)
        assert 3 * d == 2 * q + q**4
        assert 3 * (d - q**2) == q * (1 - q) ** 2 * (q + 2)
        h = q * (1 - q)
        for p in (0, h / 2, h, (q + h) / 2, q):
            length = min(p, h)
            integral = 2 * p * length - length**2
            tail = max(p - h, 0)
            assert integral + (q - h) * tail == p**2 + tail * (q - p)
    assert Fraction("0.81649658") ** 2 < Fraction(2, 3) < Fraction("0.81649659") ** 2
    print("3 d(q) = 2q + q^4.   0.81649658 < sqrt(2/3) < 0.81649659")


def check_clique_comparison():
    """Finite priority cliques from the comparison with the first review."""
    for q in (Fraction(1, 64), Fraction(1, 2), Fraction(7, 8)):
        limit = q / (2 - q)
        for size in (2, 5, 12):
            squares = sum((q * (1 - q)**i)**2 for i in range(size))
            assert squares == limit * (1 - (1 - q)**(2 * size))
            assert squares < limit < marginal_coefficient(q)
            if q == Fraction(1, 2) and size == 2:
                assert squares == Fraction(5, 16) and limit == Fraction(1, 3)
    print("At q=1/2 the K2 priority square sum is 5/16 and the clique limit is 1/3.")


def check_distance_example():
    """Exercise the seed and window inequalities with repeated seed differences."""
    sites = tuple(range(1, 8))
    edges = ({3, 6}, {4, 6}, {4, 7})
    subsets = [frozenset(s) for k in range(len(sites) + 1) for s in combinations(sites, k)]
    seeds = [s for s in subsets if all(not edge <= s for edge in edges)]
    distances = range(1, len(sites))
    budgets = {}
    for seed in seeds:
        internal = Counter(abs(x - y) for x, y in combinations(seed, 2))
        cross = Counter(abs(x - y) for x in seed for y in sites if y not in seed)
        excess = sum(max(count - 1, 0) for count in internal.values())
        # Minimum deletions to clear seed distances and leave at most two elsewhere.
        drops = sum(cross[j] if internal[j] else max(cross[j] - 2, 0) for j in distances)
        budgets[seed] = 2 * excess + drops

    for q in (Fraction(1, 64), Fraction(1, 2), Fraction(7, 8)):
        p = dict.fromkeys(sites, Fraction(0))
        for retained in subsets:
            mass = q ** len(retained) * (1 - q) ** (len(sites) - len(retained))
            chosen = max((s for s in seeds if s <= retained), key=len)
            for x in chosen:
                p[x] += mass
        d = marginal_coefficient(q)
        products = {j: sum(p[x] * p[x + j] for x in sites if x + j in p) / d
                    for j in distances}
        overloaded = {j for j in distances if products[j] > 1}
        if q == Fraction(7, 8):
            assert overloaded
        weights = {x: sum(abs(x - y) in overloaded for y in sites) for x in sites}
        seed_weights = [sum(weights[x] for x in s) for s in seeds]
        for seed, weight in zip(seeds, seed_weights):
            assert weight <= 2 * len(overloaded) + budgets[seed]
        squares = sum(weights[x] * p[x]**2 for x in sites) / d
        assert 2 * sum(products[j] for j in overloaded) <= squares <= max(seed_weights)
        excess = sum(max(r - 1, 0) for r in products.values())
        diagonal = sum(value**2 for value in p.values()) / d
        assert 2 * excess <= max(budgets.values())
        assert diagonal <= max(map(len, seeds))
        for b in (Fraction(1, 2), Fraction(3), Fraction(7, 2), Fraction(15, 2)):
            overlap = sum(max(b - j, 0) * r for j, r in products.items())
            window = (b * diagonal + 2 * overlap) / b**2
            assert sum(p.values())**2 / (d * (len(sites) + b)) <= window
            assert window <= 1 + (diagonal + 2 * excess) / b
    print("Endpoint and real-width window checks passed on seven sites at three retentions.")


def packing_loss(seed, outside, level, multiplicity, height, progressions, four_sets):
    """Discard budget from (7), before normalizing any counts by M."""
    assert height >= 1 and 2 * outside * multiplicity <= height**2
    map_loss = Fraction(8 * outside**2 * multiplicity * seed, height**2)
    edge_loss = outside * level * (1 + 300 * multiplicity + 8 * height)
    return map_loss + edge_loss + 48 * progressions + 100 * four_sets


def sqrt_bracket(value, scale):
    """Enclose scale * sqrt(value) between consecutive integers."""
    lower = isqrt(value.numerator * scale**2 // value.denominator)
    assert lower**2 <= value * scale**2 < (lower + 1)**2
    return lower, lower + 1


def check_rows():
    w = 2**32
    m = w**16
    M = m**2
    A = 24
    eps = Fraction(1, 10**8)
    g = Fraction(1, 4_000_000)
    log_two_upper = Fraction(7, 10)
    assert sum(log_two_upper**i / factorial(i) for i in range(4)) > 2
    log_m = 512 * log_two_upper
    log_M = 2 * log_m
    assert m == 2**512 and 512 * Fraction(1, 2) > 8

    # Use both sides of x <= ceil(x) <= 2x. This also handles nonsquare M.
    outer_density = Fraction(1, 10)
    assert 2 * w**14 <= outer_density * m
    query_record = 1 + 4 * w**4 * log_M
    first_size = 6 * w**18
    assert 2 * w**14 + query_record + 4 * w**18 <= first_size
    first_record = Fraction(12 * first_size, w**4)
    assert first_record / m == Fraction(72, w**2)
    assert outer_density - first_record / m >= Fraction("0.095")
    assert outer_density * m + 1 <= m

    first_level = 2 * w**4
    assert w**4 >= 12 and first_level**2 <= first_size
    first_four = first_size * first_level**3
    first_progressions = 160 * w**29
    assert first_four == 48 * w**30
    assert first_progressions**2 >= 39 * first_size**3 * first_level
    outer_loss = packing_loss(m, 23 * m, first_level, 2, w**10,
                              first_progressions, first_four) / M
    assert 22 * Fraction("0.095") > 2 + outer_loss
    assert (1 + 22) * m <= A * m

    last_size = A * m
    last_level = 2 * w**2
    assert w**2 >= 12 and last_level**2 <= last_size
    last_four = last_size * last_level**3
    last_progressions = 1040 * w**25
    assert last_four == 8 * A * w**22
    assert last_progressions**2 >= 39 * last_size**3 * last_level
    J = 3 * last_level**2
    assert J == 12 * w**4
    loss = packing_loss(last_size, last_size, last_level, J, w**12,
                        last_progressions, last_four)
    window_error = (last_size + 2 * (4 * last_four) + loss) / M
    assert window_error < eps**2

    last_record = Fraction(12 * last_size, w**2)
    seed_cost = 2 * w**14 * (1 + Fraction(9, 8) * log_m)
    query_cost = (query_record + 1) * log_M
    refinement_cost = first_record * (1 + log_m / 4) + last_record * (1 + log_m / 8)
    log_cost = (seed_cost + query_cost + refinement_cost + 2 * log_M) / m
    collected = (74 + 12 * A + (Fraction(81, 4) + Fraction(3 * A, 2)) * log_m) / w**2
    assert log_cost == collected + (Fraction(4, m) + 4 * log_M / w**12) * log_M
    rate = 2 * g**2 / A
    assert log_cost < Fraction("1.2e-15") < Fraction("5.2e-15") < rate
    print(f"Outer D/M <= {ceil(outer_loss * 10**18)}e-18.   "
          f"Window error <= {ceil(window_error * 10**19)}e-19.")
    print(f"Log cost including host size <= {ceil(log_cost * 10**18)}e-18.   "
          f"Tail rate = {rate}.")

    rows = [(2, "0.595122", "0.84163", 1023),
            (64, "0.10206249", "0.81650", 1018)]
    for reciprocal, target, coefficient, exponent in rows:
        q = Fraction(1, reciprocal)
        k, c = Fraction(target), Fraction(coefficient)
        d = marginal_coefficient(q)
        assert outer_density < k < 1 and k**2 < q * c**2
        assert q * M == 2**exponent
        assert 2**exponent < (M + 1) * q < 2**exponent + 1
        assert (2**exponent - 1) // q < M
        margin = k - last_record / m - g
        assert margin > 0 and margin**2 > (1 + eps)**2 * d
        _, root_upper = sqrt_bracket(d, 10**15)
        gap_lower = k - last_record / m - (1 + eps) * Fraction(root_upper, 10**15)
        assert gap_lower > g
        print(f"q={q}  d={d}  gap > {gap_lower * 10**12 // 1}e-12  "
              f"N >= 2^{exponent}  k={target}  c={coefficient}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_integral()
    check_clique_comparison()
    check_distance_example()
    check_rows()
