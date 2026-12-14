"""Exact finite checks for the per-triple condition and its counterexample."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
fourth = run_path(str(EXPERIMENTS / "lower-fourth/check.py"))
triple_probability = run_path(str(EXPERIMENTS / "lower-beyond/check.py"))["triple_probability"]
integrated_law = run_path(str(EXPERIMENTS / "lower-fixed-moments/check.py"))["integrated_law"]


def multiplier(excess):
    """Interpolate 3/r at the two integers bracketing the conditional mean."""
    whole = excess // 1
    fraction = excess - whole
    left = 3 + whole
    return (1 - fraction) * Fraction(3, left) + fraction * Fraction(3, left + 1)


def check_sharp_constant():
    # Extreme laws at a prescribed mean use at most two integer sizes.
    caps = {Fraction(i, d) for d in range(1, 13) for i in range(6 * d + 1)}
    for cap in caps:
        mean = 3 + cap
        values = [
            ((b - mean) * Fraction(3, a) + (mean - a) * Fraction(3, b)) / (b - a)
            for a, b in combinations(range(3, 11), 2) if a <= mean <= b
        ]
        assert min(values) == multiplier(cap)

    law = [Fraction(x, 243) for x in (125, 82, 30, 4, 2)]
    moments = [sum(comb(r, j) * p for r, p in enumerate(law)) for j in range(5)]
    assert moments == [1, Fraction(2, 3), Fraction(2, 9), Fraction(4, 81), Fraction(2, 243)]
    _, load, pairs, triples, quadruples = moments
    excess = 4 * quadruples / triples
    assert excess == load and multiplier(excess) == Fraction(5, 6)
    surplus = 1 - law[0] - load + pairs
    assert surplus == triples * multiplier(excess) == Fraction(10, 243)
    # Coefficients in units of sqrt(3).
    assert surplus / 2 == Fraction(5, 243)
    coefficient = (load - pairs + surplus) / 2
    assert coefficient == Fraction(59, 243)
    assert Fraction(42053908, 10**8)**2 < 3 * coefficient**2 < Fraction(42053909, 10**8)**2

    exp_low = sum((-load)**j / factorial(j) for j in range(16))
    exp_high = exp_low + load**16 / factorial(16)
    assert Fraction(42139313, 10**8)**2 < Fraction(3, 4) * (1 - exp_high)**2
    assert Fraction(3, 4) * (1 - exp_low)**2 < Fraction(42139314, 10**8)**2
    print(f"Sharp multiplier at {len(caps)} rational means. At C=2/3 it is 5/6.")
    print("Separated rows: surplus 10/243, coefficient 59*sqrt(3)/243 in (0.42053908, 0.42053909).")
    print("Poisson occupation coefficient in (0.42139313, 0.42139314).")


def derivative_sign(load, interval):
    d = (interval + 3) * (interval + 4)
    return 2 * d - 3 * d * load + 5 * (2 * interval + 4) * load**2 - 7 * load**3


def check_optimal_load():
    for s, endpoints in enumerate(((24, 1), (3, -16), (-16, -39))):
        assert (derivative_sign(s, s), derivative_sign(s + 1, s)) == endpoints
        d = (s + 3) * (s + 4)
        discriminant = (10 * (2 * s + 4))**2 - 4 * 21 * 3 * d
        assert discriminant < 0
    # Above load 3 the full-occupation upper bound is below f(1).
    assert Fraction(1, 6) < Fraction(5, 8)**2 / 2

    low, high = Fraction(1), Fraction(2)
    for _ in range(48):
        mid = (low + high) / 2
        if derivative_sign(mid, 1) > 0:
            low = mid
        else:
            high = mid
    assert derivative_sign(low, 1) > 0 > derivative_sign(high, 1)
    assert Fraction(115153889, 10**8) < low < high < Fraction(115153890, 10**8)
    # On this interval f(x) = sqrt(x/2) * [1-x/2+(6-x)x^2/40].
    factor_low = 1 - high / 2 + (6 - high) * low**2 / 40
    factor_high = 1 - low / 2 + (6 - low) * high**2 / 40
    assert factor_low > 0
    assert Fraction(44386616, 10**8)**2 < low / 2 * factor_low**2
    assert high / 2 * factor_high**2 < Fraction(44386617, 10**8)**2
    print("Optimized row coefficient in (0.44386616, 0.44386617), load in (1.15153889, 1.15153890).")


def reciprocal_span(triple):
    a, b, c = triple
    return Fraction(gcd(b - a, c - a), c - a)


def check_cells():
    inputs = [(0, 1, 2, 3), (0, 1, 4, 5, 11), (1, 3, 7, 12, 16), (0, 4, 8, 12, 16, 20)]
    comparisons = 0
    for points in inputs:
        n = len(points)
        diameter = points[-1] - points[0]
        for width in (Fraction(2, 3 * n), Fraction(1, 14), Fraction(1, 4)):
            # The last atom of a four-site count law is the event all four hit.
            quad_hits = {q: integrated_law(q, width)[4] for q in combinations(points, 4)}
            triple_mass = exceptional = spans = certificate = Fraction(0)
            threshold = Fraction(n - 3, 2 * diameter) / width
            for triple in combinations(points, 3):
                a, b, c = triple
                prob = triple_probability(b - a, c - b, width)
                extra = sum(hit for q, hit in quad_hits.items() if all(x in q for x in triple))
                span = reciprocal_span(triple)
                assert abs(prob - width**3) <= width**2 * span
                assert prob >= Fraction(25, 27) * width**3
                assert extra >= (n - 3) * width**2 / diameter
                if prob > 2 * width**3:
                    assert prob <= 2 * width**2 * span
                    exceptional += prob
                else:
                    assert extra / prob >= threshold
                certificate += prob * multiplier(extra / prob)
                triple_mass += prob
                spans += span
                comparisons += 1

            law = integrated_law(points, width)
            surplus = 1 - law[0] - n * width + comb(n, 2) * width**2
            assert certificate <= surplus
            assert exceptional <= 2 * width**2 * spans
            assert abs(triple_mass - comb(n, 3) * width**3) <= width**2 * spans
            assert certificate <= exceptional + multiplier(threshold) * triple_mass
    print(f"{comparisons} affine triple comparisons using exactly integrated four-site laws.")


def check_digit_family():
    points = [0]
    for t in range(1, 5):
        place = 7**(t - 1)
        points = [digit * place + x for digit in range(4) for x in points]
        assert len(points) == 4**t and max(points) < 7**t
        assert fourth["energy"](points) == 44**t
    t = 100
    n, size, cap = 4**t, 7**t, 10
    # Use the largest allowed width 1/n in the necessary condition on 1/q.
    reciprocal_min = Fraction(n - 3, cap * (size - 1)) - Fraction(1, n)
    assert reciprocal_min > 0
    max_span = 1 // reciprocal_min
    allowed_fraction = Fraction(comb(n, 2) * comb(max_span, 2), comb(n, 3))
    assert allowed_fraction < Fraction(4, 10**10)
    print("Base-seven digits: energy 44^t through t=4, fraction with excess <= 10 below 4e-10 at t=100.")


def check_integer_models():
    freiman_rank = run_path(str(EXPERIMENTS / "lower-middle-energy/check.py"))["freiman_rank"]
    for s in (3, 4, 5):
        size = s**2 + 1
        planted = set(range(s + 1)) | set(range(0, size, s))
        points = set(range(1, size, 3))
        enlarged = sorted(points | planted)
        added_span = sum(
            reciprocal_span(t) for t in combinations(enlarged, 3) if any(x not in points for x in t)
        )
        assert added_span <= 3 * len(planted) * size * (size - 1).bit_length()
        added_energy = fourth["energy"](enlarged) - fourth["energy"](points)
        assert added_energy <= 4 * len(planted) * len(enlarged)**2
        assert freiman_rank(enlarged, 7) == 2
    print("Planted integer models: energy and span bounds checked, affine map space has dimension two.")


def check_sampling():
    sample_count = 0
    for size in range(4, 12):
        sites = range(size)
        interval_sum = fourth["S_formula"](size)
        assert interval_sum == sum(reciprocal_span(t) for t in combinations(sites, 3))
        log_bound = (size - 1).bit_length()
        assert interval_sum <= size**2 * log_bound

        # Classify all ordered ambient energy solutions for an independent mean.
        solutions = Counter()
        for a, b, c in product(sites, repeat=3):
            d = a + b - c
            if 0 <= d < size:
                solutions[len({a, b, c, d})] += 1
        for n in range(3, size + 1):
            samples = comb(size, n)
            energy_bound = 6 * n**2 + Fraction(n**4, size)
            span_bound = Fraction(n**3 * log_bound, size)
            total_energy = passing = 0
            total_span = Fraction(0)
            for points in combinations(sites, n):
                energy = fourth["energy"](points)
                spans = sum(reciprocal_span(t) for t in combinations(points, 3))
                assert energy * (2 * size - 1) >= n**4
                total_energy += energy
                total_span += spans
                passing += energy <= 4 * energy_bound and spans <= 4 * span_bound
            exact_energy = sum(
                count * Fraction(comb(n, r), comb(size, r)) for r, count in solutions.items()
            )
            assert Fraction(total_energy, samples) == exact_energy <= energy_bound
            assert total_span / samples == interval_sum * Fraction(comb(n, 3), comb(size, 3))
            assert total_span / samples <= span_bound
            assert 2 * passing >= samples
            sample_count += samples
    print(f"Energy and reciprocal-span sampling estimates on all {sample_count} subsets tested.")

    k = 2**20
    n, size = k**4, k**5
    log_bound = (size - 1).bit_length()
    exceptional_bound = Fraction(8 * n * log_bound, size)
    threshold = Fraction((n - 3) * n, 2 * (size - 1))
    assert exceptional_bound == Fraction(25, 32768)
    assert threshold >= k**3 // 4 == 2**58
    print("At k=2^20: exceptional mass <= 25/32768, other conditional excesses >= 2^58.")


def check_hypergeometric():
    cases = 0
    for size, n in ((6, 3), (7, 4), (8, 5)):
        width = Fraction(2, 3 * n)
        sites = range(size)
        ambient = integrated_law(sites, width)
        samples = comb(size, n)
        direct = [integrated_law(points, width) for points in combinations(sites, n)]
        for r in range(n + 1):
            mixture = sum(
                prob * comb(x, r) * comb(size - x, n - r) / samples
                for x, prob in enumerate(ambient)
            )
            assert mixture == sum(law[r] for law in direct) / samples
            variance = sum((law[r] - mixture)**2 for law in direct) / samples
            assert variance <= 4 * n * width**2
            cases += 1
    print(f"Hypergeometric cell probabilities match direct affine integration in {cases} cases.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This checker requires assertions. Run Python without -O or -OO.")
    check_sharp_constant()
    check_optimal_load()
    check_cells()
    check_digit_family()
    check_integer_models()
    check_sampling()
    check_hypergeometric()
    print("ALL PASS")
