"""Deterministic finite-field constructions and an exhaustive short-ruler search."""
from itertools import combinations, product

import numpy as np


def prime_factors(number):
    factors = []
    divisor = 2
    while divisor * divisor <= number:
        if number % divisor == 0:
            factors.append(divisor)
            while number % divisor == 0:
                number //= divisor
        divisor += 1
    if number > 1:
        factors.append(number)
    return factors


def generator(p):
    factors = prime_factors(p - 1)
    return next(g for g in range(2, p)
                if all(pow(g, (p - 1) // q, p) != 1 for q in factors))


class Field:
    """Vectors in the polynomial basis, modulo x^d + lower coefficients."""

    def __init__(self, p, lower):
        self.p = p
        self.lower = lower
        self.degree = len(lower)
        self.one = (1,) + (0,) * (self.degree - 1)

    def mul(self, first, second):
        degree = self.degree
        coeff = [0] * (2 * degree - 1)
        for i, a in enumerate(first):
            for j, b in enumerate(second):
                coeff[i + j] += a * b
        for i in range(len(coeff) - 1, degree - 1, -1):
            lead = coeff[i] % self.p
            for j, lower in enumerate(self.lower):
                coeff[i - degree + j] -= lead * lower
        return tuple(x % self.p for x in coeff[:degree])

    def power(self, value, exponent):
        result = self.one
        while exponent:
            if exponent % 2:
                result = self.mul(result, value)
            value = self.mul(value, value)
            exponent //= 2
        return result

    def primitive(self):
        order = self.p ** self.degree - 1
        exponents = [order // q for q in prime_factors(order)]
        # Try the basis element and its translates before enumerating the field.
        for value in ((a, 1) + (0,) * (self.degree - 2) for a in range(self.p)):
            if all(self.power(value, e) != self.one for e in exponents):
                return value
        for value in product(range(self.p), repeat=self.degree):
            if any(value) and all(self.power(value, e) != self.one for e in exponents):
                return value
        raise RuntimeError("primitive field element not found")


def singer(p):
    a, b = next((a, b) for a in range(p) for b in range(1, p)
                if all((x**3 + a*x + b) % p for x in range(p)))
    field = Field(p, (b, a, 0))
    g = field.primitive()
    period = p*p + p + 1
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    traces = [(v[0] + field.power(v, p)[0] + field.power(v, p*p)[0]) % p
              for v in basis]
    marks = []
    v = field.one
    for exponent in range(period):
        if sum(a*b for a, b in zip(v, traces)) % p == 0:
            marks.append(exponent)
        v = field.mul(v, g)
    assert len(marks) == p + 1
    return period, marks


def bose(p):
    field = Field(p, (-generator(p), 0))
    g = field.primitive()
    period = p*p - 1
    v = field.one
    marks = []
    for exponent in range(period):
        if v[1] == 1:
            marks.append(exponent)
        v = field.mul(v, g)
    assert len(marks) == p
    return period, marks


def ruzsa(p):
    g = generator(p)
    marks = [i + (p-1) * ((i - pow(g, i, p)) % p) for i in range(p-1)]
    return p*(p-1), sorted(marks)


def erdos_turan(p):
    return 2*p*p, [2*p*i + i*i % p for i in range(p)]


def positive_differences(marks, period=None):
    """Check distinct positive differences and, when given, directed residues."""
    differences = np.fromiter((b-a for a, b in combinations(marks, 2)), dtype=np.int64)
    unique = np.unique(differences)
    assert len(unique) == len(differences)
    if period is not None:
        assert np.all((unique > 0) & (unique < period))
        assert not np.intersect1d(unique, period - unique, assume_unique=True).size
    return unique


def optimal_rulers(max_marks):
    """Prove optimality by exhausting all shorter diameters."""
    optimal = {1: 0}

    def extend(marks, used, size, diameter):
        remaining = size - len(marks)
        if remaining == 0:
            return marks
        last_possible = diameter - optimal[remaining]
        for mark in range(marks[-1]+1, last_possible+1):
            new = {mark-x for x in marks}
            if not new & used:
                result = extend(marks + [mark], used | new, size, diameter)
                if result is not None:
                    return result
        return None

    for size in range(2, max_marks+1):
        diameter = size * (size-1) // 2
        while (marks := extend([0], set(), size, diameter)) is None:
            diameter += 1
        optimal[size] = diameter
        if size >= 4:
            yield diameter+1, marks


# Apostolico et al., Analysis of the Golomb Ruler and the Sidon Set Problems,
# Table 2.2. These rows are validated for Sidonicity, with optimality from the source.
PUBLISHED = (
    (0, 2, 6, 24, 29, 40, 43, 55, 68, 75, 76, 85),
    (0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106),
    (0, 24, 30, 43, 55, 71, 75, 89, 104, 125, 127, 162, 167, 189,
     206, 215, 272, 275, 282, 283),
)
