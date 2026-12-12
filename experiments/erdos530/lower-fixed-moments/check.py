"""Exact finite checks for the fixed-moment obstruction on integer intervals."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, pairwise
from math import comb, gcd, prod
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]


def translation_law(points, slope, width):
    """Lengths of the sets of shifts giving each count at this slope."""
    jumps = Counter()
    for x in points:
        start = (-x * slope) % 1
        jumps[start] += 1
        jumps[(start + width) % 1] -= 1
    cuts = sorted({F(0), F(1), *jumps})
    first_shift = cuts[1] / 2
    count = sum((x * slope + first_shift) % 1 < width for x in points)
    lengths = [F(0)] * (len(points) + 1)
    for left, right in pairwise(cuts):
        if left:
            count += jumps[left]
        assert 0 <= count <= len(points)
        lengths[count] += right - left
    return lengths


def integrated_law(points, width):
    """Integrate the whole count distribution independently of lattice visibility."""
    points = sorted(points)
    points = [x - points[0] for x in points]
    differences = {y - x for x, y in combinations(points, 2)}
    cuts = {F(0), F(1)}
    for gap in differences:
        for offset in (0, width, 1 - width):
            cuts.update((k + offset) / F(gap) for k in range(gap))
    cuts = sorted(cuts)
    law = [F(0)] * (len(points) + 1)
    for left, right in pairwise(cuts):
        # Between crossings the shift endpoints have fixed order and affine gaps.
        mid = (left + right) / 2
        lengths = translation_law(points, mid, width)
        for r, mass in enumerate(lengths):
            law[r] += (right - left) * mass
    assert min(law) >= 0 and sum(law) == 1
    assert sum(r * p for r, p in enumerate(law)) == len(points) * width
    assert sum(comb(r, 2) * p for r, p in enumerate(law)) == comb(len(points), 2) * width**2
    return law


def excess(law, threshold):
    return sum(max(0, r - threshold) * p for r, p in enumerate(law))


@cache
def totient(q):
    return sum(gcd(p, q) == 1 for p in range(q))


def primitive_excess(n, width, steps):
    total = F(0)
    for q in range(1, (n - 1) // steps + 1):
        total += (n - steps * q) * F(totient(q), q)
    return width**2 * total / steps


def polynomial_with_roots(roots):
    coefficients = [1]
    for root in roots:
        expanded = [0] * (len(coefficients) + 1)
        for i, coefficient in enumerate(coefficients):
            expanded[i] -= root * coefficient
            expanded[i + 1] += coefficient
        coefficients = expanded
    return coefficients


def polynomial_mean(coefficients, moments):
    return sum(a * m for a, m in zip(coefficients, moments, strict=True))


def certified_minimum(n, moments):
    """Return when a feasible atomic law equals a feasible polynomial bound."""
    degree = len(moments) - 1
    for roots in combinations(range(1, n + 1), degree):
        g = polynomial_with_roots(roots)
        # P = 1 - g/g(0) touches the indicator at zero and the roots.
        if any(prod(r - x for x in roots) * g[0] < 0 for r in range(1, n + 1)):
            continue
        support = (0, *roots)
        weights = []
        for point in support:
            others = [x for x in support if x != point]
            basis = polynomial_with_roots(others)
            denominator = prod(point - x for x in others)
            weights.append(polynomial_mean(basis, moments) / denominator)
        if min(weights) < 0:
            continue
        for j, moment in enumerate(moments):
            assert sum(w * x**j for w, x in zip(weights, support)) == moment
        lower = 1 - polynomial_mean(g, moments) / g[0]
        assert lower == 1 - weights[0]
        return lower
    raise AssertionError("no matching primal and dual certificates")


def check_interval_laws():
    pair_min = run_path(str(EXPERIMENTS / "lower-method/check.py"))["occupancy_minimum"]
    triple_min = run_path(str(EXPERIMENTS / "lower-beyond/check.py"))["minimum_occupation"]
    gap_integral = run_path(str(EXPERIMENTS / "beyond2/triples.py"))["occupied_exact"]
    excess_checks = wide_checks = lp_checks = 0
    for n in (4, 5, 6, 7, 8, 9, 12, 15):
        widths = {F(1, 2 * n), F(2, 3 * n), F(1, n - 1), F(3, 2 * n), F(3, n), F(1, 5)}
        for width in sorted(widths):
            law = integrated_law(range(n), width)
            thin = (n - 1) * width <= 1
            for s in range(1, n + 1):
                if thin or s + 1 > 2 * (n - 1) * width + 2:
                    assert excess(law, s) == primitive_excess(n, width, s)
                    excess_checks += 1
                    wide_checks += int(not thin and s < n)
            reciprocal = 1 / (2 * width)
            if reciprocal.denominator == 1:
                m = int(reciprocal)
                assert 1 - law[0] == gap_integral(range(n), m) / m
            if n > 9:
                continue
            max_degree = min(6, n)
            moments = [sum(p * r**j for r, p in enumerate(law)) for j in range(max_degree + 1)]
            minima = [certified_minimum(n, moments[:d + 1]) for d in range(2, max_degree + 1)]
            assert minima[0] == pair_min(n, width)
            assert minima[1] == triple_min(n, moments[:4])
            assert minima == sorted(minima) and minima[-1] <= 1 - law[0]
            lp_checks += len(minima)
            if n == 4 and width == F(1, 6):
                assert minima == [F(1, 2), F(77, 144), F(29, 54)]
                assert minima[-1] == 1 - law[0]
            if n == 8 and width == F(1, 12):
                print("n=8, h=1/12: minima for d=2..6 =", ", ".join(map(str, minima)))
                print("n=8, h=1/12: actual occupation =", 1 - law[0])

    # The collinearity condition matters for the complete interval law.
    wide = F(3, 4)
    assert excess(integrated_law(range(4), wide), 1) != primitive_excess(4, wide, 1)
    print(f"{excess_checks} exact excess identities, including {wide_checks} wide-strip tails with s<n.")
    print(f"{lp_checks} moment minima certified by matching rational laws and polynomial minorants.")


def four_moment_law(n, mean, pairs, triples, quadruples):
    """The extremizing law at critical load when its five masses are feasible."""
    center = 3 + 4 * quadruples / triples
    k = center.numerator // center.denominator
    assert 3 <= k < n
    weights = {
        k: triples * (k + 1 - center) / comb(k, 3),
        k + 1: triples * (center - k) / comb(k + 1, 3),
    }
    weights[2] = pairs - sum(comb(r, 2) * w for r, w in weights.items())
    weights[1] = mean - sum(r * w for r, w in weights.items())
    weights[0] = 1 - sum(weights.values())
    assert min(weights.values()) >= 0
    for j, moment in enumerate((1, mean, pairs, triples, quadruples)):
        assert sum(comb(r, j) * w for r, w in weights.items()) == moment
    correction = 3 * triples * ((k + 1 - center) / k + (center - k) / (k + 1))
    assert 1 - weights[0] == mean - pairs + correction
    return 1 - weights[0]


def check_fourth_moment():
    for n in (8, 32, 128, 512, 2048):
        width = F(2, 3 * n)
        mean, pairs = n * width, comb(n, 2) * width**2
        tails = [primitive_excess(n, width, s) for s in range(1, n)]
        triples = sum((s - 1) * tail for s, tail in enumerate(tails, 1))
        quadruples = sum(comb(s - 1, 2) * tail for s, tail in enumerate(tails, 1))
        minimum = four_moment_law(n, mean, pairs, triples, quadruples)
        if n == 8:
            assert minimum == F(1327, 2520)  # Independently certified in check_interval_laws.
        if n == 2048:
            scale = 100000
            print(f"n={n}: floor(100000 L2)={int(scale * (mean - pairs))}, "
                  f"floor(100000 L4)={int(scale * minimum)}, "
                  f"floor(100000 occupation)={int(scale * (mean - tails[0]))}.")


def check_dense_restrictions():
    cases = 0
    for length in (5, 6, 8):
        full = tuple(range(length))
        width = F(2, 3 * length)
        full_law = integrated_law(full, width)
        for subset in (full[::2], full[1:], tuple(x for x in full if x % 3 != 1)):
            law = integrated_law(subset, width)
            density = F(len(subset), 2 * length - 1)
            for s in (F(1, 3), 1, 2, 3):
                assert density * excess(full_law, s / density) <= excess(law, s) <= excess(full_law, s)
                cases += 1
    print(f"{cases} rational translation bounds checked for perforated intervals.")


def check_constants():
    # The integral test encloses zeta(2) with rational endpoints.
    terms = 600
    partial = sum(F(1, j*j) for j in range(1, terms + 1))
    zeta_lower = partial + F(1, terms + 1)
    zeta_upper = partial + F(1, terms)
    low = F(2, 3) - F(2, 9) / zeta_lower
    high = F(2, 3) - F(2, 9) / zeta_upper
    assert F(53157, 100000) < low <= high < F(53158, 100000)
    assert F(4603, 10000)**2 < F(3, 4) * low**2 <= F(3, 4) * high**2 < F(4604, 10000)**2
    assert F(3, 4) * F(4, 9)**2 == F(4, 27)
    print("True critical occupation in (0.53157, 0.53158), coefficient in (0.4603, 0.4604).")


if __name__ == "__main__":
    check_interval_laws()
    check_fourth_moment()
    check_dense_restrictions()
    check_constants()
