"""Recompute the integer lower certificate for the untouchable gcd-class sum."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import floor, gcd, prod
from typing import NamedTuple


Q = 10**9
FACTORS = ((2, 6), (3, 3), (5, 2)) + tuple(
    (p, 1) for p in (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
)


def divisor_classes(factors):
    """Yield (d, s(d), phi(M/d)) once per divisor exponent vector."""
    for exponents in product(*(range(a + 1) for _, a in factors)):
        d = sigma = multiplicity = 1
        for (p, a), e in zip(factors, exponents):
            power = p**e
            d *= power
            sigma *= (p * power - 1) // (p - 1)
            if e < a:
                multiplicity *= (p - 1) * p**(a - e - 1)
        yield d, sigma - d, multiplicity


class Totals(NamedTuple):
    divisors: int
    even_abundant: int
    multiplicity_sum: int
    numerator: int


def certificate(modulus, classes):
    divisors = even_abundant = multiplicity_sum = numerator = 0
    for d, s, multiplicity in classes:
        divisors += 1
        multiplicity_sum += multiplicity
        if d % 2 == 0 and s > d:
            even_abundant += 1
            numerator += Q * multiplicity * (s - d) // (modulus * s)
    return Totals(divisors, even_abundant, multiplicity_sum, numerator)


def check_small(modulus, factors):
    """Compare every class and the rounded sum with a direct enumeration."""
    counts = Counter(gcd(modulus, y) for y in range(modulus))
    direct = []
    terms = []
    for d, count in counts.items():
        s = sum(k for k in range(1, d) if d % k == 0)
        direct.append((d, s, count))
        if d % 2 == 0 and s > d:
            terms.append(Fraction(count, modulus) * (1 - Fraction(d, s)))

    classes = sorted(divisor_classes(factors))
    if classes != sorted(direct):
        raise ValueError(f"Divisor classes disagree with direct enumeration for M={modulus}")
    result = certificate(modulus, classes)
    expected = Totals(len(counts), len(terms), modulus, sum(floor(Q * t) for t in terms))
    if result != expected:
        raise ValueError(f"M={modulus} gave {result}, expected {expected}")
    return result


def main():
    print("M divisors even_abundant multiplicity_sum rounded_numerator")
    for modulus, factors in (
        (1, ()),
        (12, ((2, 2), (3, 1))),
        (60, ((2, 2), (3, 1), (5, 1))),
        (5040, ((2, 4), (3, 2), (5, 1), (7, 1))),
    ):
        print(modulus, *check_small(modulus, factors))

    modulus = prod(p**a for p, a in FACTORS)
    result = certificate(modulus, divisor_classes(FACTORS))
    expected_modulus = 18_839_176_317_604_843_200
    expected = Totals(172_032, 146_226, expected_modulus, 60_126_877)
    if modulus != expected_modulus or result != expected:
        raise ValueError(f"M={modulus} gave {result}, expected M={expected_modulus} and {expected}")
    print(modulus, *result)

    if 50 * result.numerator <= 3 * Q:
        raise ValueError("The rounded sum does not exceed 3/50")
    print(f"{result.numerator}/{Q} > 3/50  ({50 * result.numerator} > {3 * Q})")


if __name__ == "__main__":
    main()
