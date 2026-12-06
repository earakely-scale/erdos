"""Exact finite Fourier checks for SMALL_SPECTRUM.md, using only the standard library."""

from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from exact_cyclic import cyclotomic, polynomial_quotient


def trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, factor=1):
    out = [0] * max(len(a), len(b))
    for j, c in enumerate(a):
        out[j] += c
    for j, c in enumerate(b):
        out[j] += factor * c
    return trim(out)


def multiply(a, b):
    out = [0] * (len(a) + len(b))
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            out[i + j] += c * d
    return trim(out)


def evaluate(poly, x):
    value = 0
    for c in reversed(poly):
        value = value * x + c
    return value


class RealCyclotomic:
    """Integer polynomials evaluated at 2 cos(2π/n), for n >= 2."""

    def __init__(self, n):
        self.n = n
        if n == 2:
            self.minimal = [2, 1]
            return
        # C_j(z+1/z) = z^j + z^(-j).
        self.cosines = [[2], [0, 1]]
        for j in range(2, n // 2 + 1):
            self.cosines.append(add([0] + self.cosines[j - 1], self.cosines[j - 2], -1))
        phi = cyclotomic(n)
        d = (len(phi) - 1) // 2
        assert n >= 3 and len(phi) == 2 * d + 1 and phi == phi[::-1]
        self.minimal = [phi[d]]
        for j in range(1, d + 1):
            self.minimal = add(self.minimal, self.cosines[j], phi[d + j])
        # At j=1, 4 sin²(π/n) < 40/n². For 2 <= j <= n/2 it is
        # 4 sin²(πj/n) >= 16j²/n² >= 64/n². Only the largest root is here.
        self.lo = max(Q(-2), 2 - Q(49, n * n))
        self.hi = Q(2)
        assert evaluate(self.minimal, self.lo) < 0 < evaluate(self.minimal, self.hi)

    def real(self, coefficients):
        """Convert a conjugation-symmetric sum of roots of unity to a real polynomial."""
        n = self.n
        poly = [coefficients[0]]
        for j in range(1, (n + 1) // 2):
            assert coefficients[j] == coefficients[n - j]
            poly = add(poly, self.cosines[j], coefficients[j])
        if n % 2 == 0:
            poly = add(poly, [-coefficients[n // 2]])
        return trim(polynomial_quotient(poly, self.minimal)[1])

    def sign(self, poly):
        poly = trim(polynomial_quotient(poly, self.minimal)[1])
        if len(poly) <= 1:
            value = poly[0] if poly else 0
            return (value > 0) - (value < 0)
        # A nonzero reduced polynomial cannot vanish at the primitive root.
        # The derivative bound certifies the sign throughout the isolating interval.
        derivative_bound = sum(i * abs(c) * 2 ** (i - 1) for i, c in enumerate(poly) if i)
        while True:
            midpoint = (self.lo + self.hi) / 2
            value = evaluate(poly, midpoint)
            if abs(value) > derivative_bound * (self.hi - self.lo) / 2:
                return (value > 0) - (value < 0)
            direction = evaluate(self.minimal, midpoint)
            if direction > 0:
                self.hi = midpoint
            elif direction < 0:
                self.lo = midpoint
            else:
                return (value > 0) - (value < 0)


def correlation(a, b, n):
    """Coefficients of A(z) conjugate(B(z)) on the n-th roots of unity."""
    counts = Counter()
    for i, v in a.items():
        for j, w in b.items():
            counts[(i - j) % n] += v * w
    return counts


def sqrt_lower(x):
    """A rational lower bound; comparisons using it certify the stated inequalities."""
    scale = 10 ** 12
    return Q(isqrt(x.numerator * scale * scale // x.denominator), scale)


def check_group(moduli, A, X, Y):
    group = list(product(*(range(n) for n in moduli)))
    zero = group[0]
    order, k = len(group), len(A)
    n = lcm(*moduli)
    field = RealCyclotomic(n)

    def combine(a, b, sign):
        return tuple((u + sign * v) % q for u, v, q in zip(a, b, moduli))

    def counts(P, T, sign):
        return Counter(combine(p, t, sign) for p in P for t in T)

    assert len(X) == len(Y) == k and all(len(P) == len(set(P)) for P in (A, X, Y))
    internal = [counts(P, P, -1) for P in (A, X, Y)]
    total = internal[0] + internal[1] + internal[2]
    assert all(count == 1 for gap, count in total.items() if gap != zero)
    assert not (set(counts(X, Y, -1)) & (set(internal[0]) - {zero}))
    offdiag = {combine(a, b, 1) for a in A for b in A if a != b}
    x_sums = counts(X, X, 1)
    assert not (set(x_sums) & offdiag)
    assert not (set(counts(X, Y, 1)) & set(counts(A, A, 1)))

    r = counts(X, A, -1) + counts(A, X, -1) + counts(Y, A, -1)
    m = sum(v == 2 for v in r.values())
    shared = len(set(X) & set(Y))
    h, delta = order - len(total), order - 3 * k * k
    assert h == order - 1 - 3 * k * (k - 1)
    assert max(r.values()) <= 2 and order - len(r) == delta + m
    assert m == k * shared + sum(x_sums[combine(a, a, 1)] for a in A) <= 3 * k
    den = k * k * (order - 1)
    U = Q((h + 1) * (order - h - 1), den)
    V = Q(order * (delta + 2 * m) - delta * delta, den)
    M = Q(order - k, order - 1)
    J = Q(order * (2 * k - 1) - k ** 3, k * (order - 1))
    L = Q(order * (k + 2 * shared) - 3 * k * k, k * (order - 1))
    scales = (U * k * k, V * k * k, M * k, J * k * k, L * k)
    totals = [[] for _ in scales]
    thresholds = (Q(1, 50), Q(1, 3), Q(1), Q(5, 2))
    small = Counter()
    outside = {t: [] for t in thresholds}
    large = 0
    for char in group[1:]:
        def phases(P):
            return Counter(sum(c * g * (n // q) for c, g, q in zip(char, point, moduli)) % n
                           for point in P)

        a, x, y = (phases(P) for P in (A, X, Y))
        a2, x2, y2 = (correlation(p, p, n) for p in (a, x, y))
        centered = a2 + x2 + y2
        centered[0] -= 3 * k
        rho = correlation(x + y, a, n) + correlation(a, x, n)
        f = y2 + correlation(x, y, n) + correlation(y, x, n)
        values = [correlation(centered, centered, n), correlation(rho, rho, n),
                  a2, correlation(a2, a2, n), f]
        polys = [field.real(v) for v in values]
        for i, p in enumerate(polys):
            totals[i] = add(totals[i], p)
        _, rho2, power_a, _, form = polys
        f2 = multiply(form, form)
        power_xy = field.real(x2 + y2)
        # The two eigenvalue bounds and (5), after squaring and clearing powers of k.
        assert field.sign(add(add(multiply(power_xy, power_xy), multiply(power_xy, form)),
                              f2, -1)) >= 0
        assert field.sign(add(multiply(power_a, f2), multiply(power_xy, rho2), -5)) <= 0
        large += field.sign(add(add(power_a, power_xy), [-6 * k])) > 0
        for t in thresholds:
            if field.sign(add(power_a, [-k * t])) <= 0:
                small[t] += 1
            else:
                outside[t] = add(outside[t], f2)

    for total_poly, expected in zip(totals, scales):
        assert field.sign(add(total_poly, [-(order - 1) * expected])) == 0
    phi_lower = (1 + sqrt_lower(Q(5))) / 2
    for t in thresholds:
        p = Q(small[t], order - 1)
        assert L <= phi_lower * (3 * p + sqrt_lower(U * p)) + sqrt_lower(10 * M * V / t)
        sharper = (sqrt_lower(M + L) + sqrt_lower(M)) * sqrt_lower(V / t)
        assert L <= phi_lower * (3 * p + sqrt_lower(U * p)) + sharper
        assert p <= 1 - max(M - t, 0) ** 2 / J
        rhs_lower = 30 * V / t + 4 * phi_lower ** 2 * U
        assert field.sign(add(outside[t], [-den * rhs_lower])) <= 0
    return m, shared, U, V, large, [small[t] for t in thresholds]


def finite_consequence():
    k = 10 ** 8
    assert Q(81, 50) ** 2 - Q(81, 50) - 1 > 0
    assert Q(3, k) < Q(1, 5000) ** 2
    assert Q(10 * 601 * 1000, 100 * k) < Q(1, 40) ** 2
    assert Q(81, 50) * (Q(3, 5) + Q(1, 5000)) + Q(1, 40) < 1 - Q(1, k)
    assert 1 - Q(1, k) - Q(1, 1000) > Q(9989, 10000)
    assert Q(3, 5) * Q(9989, 10000) ** 2 > Q(299, 500)
    # sqrt(6) + sqrt(12) < 6 and phi < 5/3 give a proportion > 1/10 at B=12.
    assert Q(49, 20) ** 2 > 6 and Q(7, 2) ** 2 > 12 and Q(49, 20) + Q(7, 2) < 6
    assert Q(5, 3) ** 2 - Q(5, 3) - 1 > 0
    k = 2500
    n = 3 * k * k
    assert Q(6 * n, n - 1) < Q(49, 20) ** 2
    assert Q(3, 10 * k) < Q(11, 1000) ** 2
    assert 2 + Q(2, k) < Q(71, 50) ** 2
    assert Q(81, 50) * (Q(3, 10) + Q(11, 1000)) + Q(121, 50) * Q(49, 20) / 12 < 1 - Q(1, k)


def main():
    with redirect_stdout(StringIO()):
        inherited = run_path(str(Path(__file__).with_name("check_examples.py")))
    fixtures = [
        (2, [0], [0], [1]),
        (3, [0], [1], [0]),
        (9, [0, 1], [0, 3], [3, 5]),
        (10, [0, 1], [0, 2], [4, 7]),
        (12, [0, 1], [0, 3], [5, 7]),
        (27, [0, 1, 4], [1, 10, 26], [8, 15, 20]),
        (48, [0, 1, 5, 21], [1, 9, 32, 43], [24, 34, 43, 46]),
        *inherited["EX"],
    ]
    checked = 0
    print("group   k  repeats common  U V  count(S>6)  counts at t=1/50,1/3,1,5/2")
    for n, a, x, y in fixtures:
        assert inherited["cyclic_conditions"](n, a, x, y)
        assert inherited["admissible"](n, a, x, y)
        m, shared, U, V, large, small = check_group((n,), *[[(v,) for v in p] for p in (a, x, y)])
        print(f"Z/{n:<4} {len(a):>2} {m:>6} {shared:>6}  {U} {V} {large:>5}       {small}")
        if n == 48 and m == 7:
            assert (U, V) == (Q(27, 47), Q(42, 47))
        checked += n - 1
    # The embedded four-point fixture creates a nontrivial character trivial on all points.
    n, a, x, y = next(row for row in fixtures if row[0] == 48)
    points = [[(v, 0) for v in p] for p in (a, x, y)]
    m, shared, U, V, large, small = check_group((n, 2), *points)
    assert large > 0 and m == 7 and shared == 1
    checked += 2 * n - 1
    print(f"Z/{n} x Z/2: U={U}, V={V}, count(S>6)={large}, small counts={small}")
    # Here A-A and X-X generate different direct factors of a noncyclic group.
    a = [(0, 0), (1, 0)]
    x = [(0, 0), (0, 1)]
    y = [(0, 1), (1, 2)]
    m, shared, U, V, large, small = check_group((4, 4), a, x, y)
    assert shared == 1
    checked += 15
    print(f"Z/4 x Z/4: U={U}, V={V}, count(S>6)={large}, small counts={small}")
    finite_consequence()
    print(f"All five identities and both pointwise bounds hold on the fixtures, "
          f"covering {checked} nontrivial characters and four exact cutoffs per fixture.")
    print("For N=3k², k>=2500, a fraction >1/10 have |A-hat|<=12.")
    print("For N=3k², k>=10^8, the finite estimates give 1/5 < p_(1/1000) < 201/500.")


if __name__ == "__main__":
    main()
