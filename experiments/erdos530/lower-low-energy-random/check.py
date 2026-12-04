"""Exact finite checks for Poisson fibres of a uniform fixed-size sample."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, exp, factorial, isqrt, sqrt
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
torus_integral = run_path(str(EXPERIMENTS / "lower-small-doubling/verify.py"))["torus_integral"]
occupied_exact = run_path(str(EXPERIMENTS / "beyond2/triples.py"))["occupied_exact"]


def phase_tails(points, m):
    """Probabilities of at least r hits in a uniform cell, from r=0 to |points|+1."""
    def count_at_least(cells, threshold):
        return sum(count >= threshold for count in Counter(cells).values())

    stats = [lambda cells, r=r: count_at_least(cells, r) for r in range(1, len(points) + 1)]
    integrals = torus_integral(points, m, stats)
    # All 2m half-cells are equivalent after the common phase shift.
    return [Fraction(1), *(value / (2 * m) for value in integrals), Fraction(0)]


def hypergeometric_tail(population, marked, draws, threshold):
    low = max(threshold, draws - (population - marked))
    high = min(draws, marked)
    ways = sum(comb(marked, j) * comb(population - marked, draws - j)
               for j in range(low, high + 1))
    return Fraction(ways, comb(population, draws))


def binomial_tail(draws, h, threshold):
    return sum(comb(draws, j) * h**j * (1 - h)**(draws - j)
               for j in range(threshold, draws + 1))


def finite_population_error(population, draws, h):
    if population == 1:
        return Fraction(0)
    return Fraction(draws * (draws - 1), population - 1) * h * (1 - h)


def check_host(host, draws, m):
    population = len(host)
    h = Fraction(1, 2 * m)
    full_tails = phase_tails(host, m)
    mass = [upper - lower for upper, lower in zip(full_tails, full_tails[1:])]
    assert min(mass) >= 0 and sum(mass) == 1
    assert sum(k * prob for k, prob in enumerate(mass)) == population * h
    variance = sum((k - population * h) ** 2 * prob for k, prob in enumerate(mass))
    assert variance == population * h * (1 - h)

    sample_tails = {}
    energy_total = 0
    for sample in combinations(host, draws):
        tails = phase_tails(sample, m)
        assert tails[1] == occupied_exact(sample, m) / m
        sample_tails[frozenset(sample)] = tails
        sums = Counter(a + b for a in sample for b in sample)
        energy_total += sum(count**2 for count in sums.values())
    sample_count = comb(population, draws)
    energy_bound = 2 * draws**2 - draws + Fraction(draws**4 + 2 * draws**3, population)
    assert Fraction(energy_total, sample_count) <= energy_bound

    bias = finite_population_error(population, draws, h)
    for r in range(1, draws + 1):
        curve = [hypergeometric_tail(population, k, draws, r) for k in range(population + 1)]
        for k in range(population - 1):
            curvature = curve[k + 2] - 2 * curve[k + 1] + curve[k]
            assert abs(curvature) * population * (population - 1) <= draws * (draws - 1)
        mixture = sum(prob * tail for prob, tail in zip(mass, curve))
        assert mixture == sum(tails[r] for tails in sample_tails.values()) / sample_count
        assert abs(mixture - binomial_tail(draws, h, r)) <= bias

    for a, b in combinations(sample_tails, 2):
        if len(a - b) == 1:
            assert all(abs(x - y) <= h for x, y in zip(sample_tails[a], sample_tails[b]))
    means = []
    for r in (1, 3):
        if r <= draws:
            mean = sum(tails[r] for tails in sample_tails.values()) / sample_count
            means.append(f"F_{r}={mean}")
    print(f"M={population}, N={draws}, m={m}, #samples={sample_count}, {', '.join(means)}")


def check_prime_field():
    """A nonconstant affine map permutes a full prime-field host."""
    for prime, draws in ((1009, 20), (10007, 80), (100003, 300)):
        assert all(prime % d for d in range(2, isqrt(prime) + 1))
        m = 2 * draws // 5
        marked = prime // (2 * m)
        h = Fraction(marked, prime)
        zero_slope = Fraction(1, prime)
        bias = finite_population_error(prime, draws, h)
        tails = []
        for r in (1, 3):
            permuted = hypergeometric_tail(prime, marked, draws, r)
            mean = (1 - zero_slope) * permuted + zero_slope * h
            assert abs(mean - binomial_tail(draws, h, r)) <= bias
            tails.append(f"F_{r}={float(mean):.8f}")
        print(f"Prime-field M={prime}, N={draws}, m={m}, {', '.join(tails)}")


def exp_partial(x, degree):
    return sum(x**j / factorial(j) for j in range(degree + 1))


def check_constants():
    # Rational lower bounds for exp are sufficient for each strict comparison.
    assert exp_partial(Fraction(2, 3), 3) == Fraction(157, 81)
    assert 1 - Fraction(17, 9) / Fraction(157, 81) == Fraction(4, 157)
    assert Fraction(5, 8) * Fraction(4, 157) > Fraction(1, 64)
    assert exp_partial(Fraction(5, 4), 5) > Fraction(125, 36)
    assert Fraction(2, 5) * Fraction(89, 125)**2 > Fraction(9, 20)**2 > Fraction(4, 27)

    draws, population, q = 10**6, 10**9, 631
    assert all(q % d for d in range(2, isqrt(q) + 1))
    m = q**2 + q + 1
    assert m == 398793
    h = Fraction(1, 2 * m)
    rate = draws * h
    bias = draws * h**2 + finite_population_error(population, draws, h)
    t = Fraction(1, 400)
    assert 2 * t**2 / (draws * h**2) > 7
    assert exp_partial(Fraction(7), 6) > 400
    lower_size = (q + 1) * (1 - 1 / exp_partial(rate, 6) - bias - t)
    assert lower_size > 449
    raw_fourth = Fraction(draws, 2) - Fraction(comb(draws - 1, 4), 16 * m * population)
    assert raw_fourth < 0

    print(f"c=2/5 coefficient {sqrt(2 / 5) * (1 - exp(-5 / 4)):.10f}, above 9/20")
    print(f"N={draws}, M={population}, finite lower bound {float(lower_size):.6f}, "
          f"at least 450 elements with probability above 0.99")
    print(f"On the interval host the raw degree-four upper estimate is {float(raw_fourth):.3f}.")


if __name__ == "__main__":
    check_host((0,), 1, 1)
    check_host((0, 1, 3, 4), 4, 1)
    check_host(tuple(range(-2, 5)), 4, 2)
    check_host((-3, -1, 0, 4, 7, 9), 3, 3)
    check_prime_field()
    check_constants()
