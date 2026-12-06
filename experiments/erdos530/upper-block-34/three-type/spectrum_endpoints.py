"""Verify both endpoints of the degree-four moment problem over Q(sqrt(5))."""

import json
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from verify_moment_point import EQ, LO, orbit_moments


@dataclass(frozen=True)
class Quadratic:
    """The real number a + b sqrt(5), with rational coordinates."""

    a: Q
    b: Q = Q(0)

    def __add__(self, other):
        other = as_quadratic(other)
        return Quadratic(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Quadratic(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-as_quadratic(other))

    def __mul__(self, other):
        other = as_quadratic(other)
        return Quadratic(self.a * other.a + 5 * self.b * other.b,
                         self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert exponent >= 0
        value = as_quadratic(1)
        for _ in range(exponent):
            value *= self
        return value

    def sign(self):
        if self.a * self.b >= 0:
            value = self.a if self.a else self.b
        else:
            value = (self.a * self.a - 5 * self.b * self.b) * self.a
        return (value > 0) - (value < 0)


def as_quadratic(value):
    return value if isinstance(value, Quadratic) else Quadratic(Q(value))


def nonzero_moment(exponents, u2, v2):
    """Average a monomial on the four sign choices with nonzero first coordinate."""
    a, b, c, d, e, f = exponents
    degree = c + d + e + f
    if degree % 2:
        return Q(0)
    r2 = 3 - 5 * u2 - v2
    assert r2 > 0 and u2 >= 0 and v2 >= 0
    # In the conjugate pair of phases only even total powers of i*sqrt(v2) survive.
    total = Q(0)
    for p in range(c + 1):
        for q in range(d + 1):
            if (p + q) % 2 == 0:
                j = (p + q) // 2
                coefficient = comb(c, p) * comb(d, q) * (-1) ** (j + q)
                total += coefficient * u2 ** (degree // 2 - j) * v2 ** j
    return total * (-2) ** (e + f) * r2 ** ((a + b) // 2)


def zero_moment(exponents, x2, y2, xy):
    """The last two coordinates are real, with given squares and signed product."""
    a, b, c, d, e, f = exponents
    if a + b:
        return Q(0)
    m, n = c + d, e + f
    assert m % 2 == n % 2
    return x2 ** (m // 2) * y2 ** (n // 2) * xy ** (m % 2)


def checked_moments(evaluator, *coordinates):
    """Zero average square on an orbit verifies each identity at every atom in it."""
    m = {name: as_quadratic(evaluator(exp, *coordinates)) for name, exp, _ in EQ + LO}
    sphere = m["|a|^4"] + m["|x|^4"] + m["|y|^4"]
    sphere += 2 * (m["|a|^2|x|^2"] + m["|a|^2|y|^2"] + m["|x|^2|y|^2"])
    sphere += 9
    sphere -= 6 * (m["|a|^2"] + m["|x|^2"] + m["|y|^2"])
    residual = 2 * m["|a|^2|x|^2"] + m["|a|^2|y|^2"]
    residual += 2 * (m["|a|^2 x y*"] + m["a^2 x*^2"] + m["a^2 x* y*"])
    assert sphere.sign() == residual.sign() == 0
    return m


def verify_law(nonzero, zero, target):
    orbits = []
    for u2, v2, weight in nonzero:
        assert u2 >= 0 and v2 >= 0 and 3 - 5 * u2 - v2 > 0 and weight.sign() > 0
        orbits.append((weight, checked_moments(nonzero_moment, u2, v2)))
    for x2, y2, xy, weight in zero:
        assert weight.sign() > 0 and x2.sign() >= 0 and y2.sign() >= 0
        assert x2 + y2 == as_quadratic(3) and xy * xy == x2 * y2
        orbits.append((weight, checked_moments(zero_moment, x2, y2, xy)))
    assert sum(w for *_, w in zero) == target
    for index, (name, _, required) in enumerate(EQ + LO):
        value = sum(weight * moments[name] for weight, moments in orbits)
        sign = (value - required).sign()
        assert (sign == 0 if index < len(EQ) else sign >= 0), (name, value)


def check_stored_point():
    """Cross-check the monomial formulas against the accepted independent evaluator."""
    data = json.loads((HERE / "moment_point.json").read_text())
    nonzero, zero = [], []
    for orbit in data["orbits"]:
        reference = orbit_moments(orbit)
        w = as_quadratic(Q(orbit["weight"]))
        if orbit["type"] == "N":
            args = (Q(orbit["u"]) ** 2, Q(orbit["v"]) ** 2)
            fun = nonzero_moment
            nonzero.append((*args, w))
        else:
            assert Q(orbit["t"]) == 1
            c, s = Q(orbit["c"]), Q(orbit["s"])
            args = tuple(map(as_quadratic, (3 * c, 3 * (1 - c), 3 * s)))
            fun = zero_moment
            zero.append((*args, w))
        for name, exp, _ in EQ + LO:
            assert as_quadratic(fun(exp, *args)) == as_quadratic(reference[name])
    verify_law(nonzero, zero, as_quadratic(Q(13, 63)))


def main():
    d = Quadratic(Q(0), Q(1))
    z = (d - 1) * Q(1, 6)
    phi = (d + 1) * Q(1, 2)
    assert 3 * phi * z == as_quadratic(1)
    # (u^2, v^2, rational and sqrt(5) numerators of the weight, denominator)
    table = [
        (0, Q(3, 2), 65, -29, 30),
        (0, 2, -20, 9, 5),
        (0, Q(5, 2), 81, -33, 40),
        (Q(1, 6), 0, -9, 9, 40),
        (Q(1, 6), 1, 75, -27, 80),
        (Q(1, 2), 0, 21, -5, 80),
    ]
    lower = [(Q(u), Q(v), Quadratic(Q(a, den), Q(b, den))) for u, v, a, b, den in table]
    x2 = as_quadratic(Q(3, 2)) - d * Q(3, 10)
    y2 = as_quadratic(3) - x2
    xy = d * Q(3, 5)
    assert y2 + 2 * xy == 3 * phi and y2 == phi ** 2 * x2
    verify_law(lower, [(x2, y2, xy, z)], z)

    upper = [(Q(1, 6), Q(1, 2), as_quadratic(Q(3, 5)))]
    zero = []
    for swap in (-1, 1):
        x2 = (as_quadratic(3) + swap * d) * Q(1, 2)
        y2 = as_quadratic(3) - x2
        for xy, weight in [(1, Q(3, 20)), (-1, Q(1, 20))]:
            zero.append((x2, y2, as_quadratic(xy), as_quadratic(weight)))
    verify_law(upper, zero, as_quadratic(Q(2, 5)))
    check_stored_point()
    print("Each orbit satisfies S=3 and R=0 by exact zero mean squares.")
    print(f"Both endpoints and the stored 13/63 law satisfy all {len(EQ)} equalities "
          f"and {len(LO)} inequalities exactly.")
    print("Full relaxed interval: [(sqrt(5)-1)/6, 2/5].")


if __name__ == "__main__":
    main()
