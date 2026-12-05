"""Exact finite checks for the divisor-window proof. Run with Python 3."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod


def factor(n):
    """Trial factorization of a positive integer."""
    result = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        result[n] = 1
    return result


def smooth_part(factors, cutoff):
    return prod(p**v for p, v in factors.items() if p <= cutoff)


def radical_divisors(factors, cutoff):
    divisors = [1]
    for p in factors:
        if p > cutoff:
            divisors += [v * p for v in divisors]
    return divisors


@dataclass(frozen=True)
class Case:
    x: int
    lower: int
    upper: int
    y: int
    z: int
    small_cap: int
    medium_cap: int
    prime_cap: int


def check_window(case):
    """Compare divisor multiples with the independent (m,v,p,q) cover."""
    x, a, b = case.x, case.lower, case.upper
    y, z = case.y, case.z
    assert 1 <= y <= z and case.medium_cap <= a <= b <= x
    factors = [None] + [factor(n) for n in range(1, x + 1)]
    primes = [p for p in range(2, x + 1) if factors[p] == {p: 1}]

    raw = {(n, d) for d in range(a + 1, b + 1) for n in range(d, x + 1, d)}
    eligible = {
        n for n in range(case.medium_cap * b + 1, x + 1)
        if smooth_part(factors[n], z) <= case.medium_cap
        and smooth_part(factors[n], y) <= case.small_cap
        and all(v == 1 for p, v in factors[n].items() if p > y)
        and sum(p > y for p in factors[n]) <= case.prime_cap
    }
    good_pairs = {(n, d) for n, d in raw if n in eligible}
    good_inputs = {n for n, _ in good_pairs}

    # List candidate tuples from m and v alone, before seeing any divisor d.
    tuples = set()
    counted = 0
    for m in range(1, x // (z + 1)**2 + 1):
        if sum(p > y for p in factors[m]) > case.prime_cap:
            continue
        vs = radical_divisors(factors[m], y)
        assert len(set(vs)) == len(vs) <= 2**case.prime_cap
        for v in vs:
            start = bisect_right(primes, max(z, a // (v * case.small_cap)))
            stop = bisect_right(primes, b // v)
            for p in primes[start:stop]:
                first_q = bisect_right(primes, z)
                after_q = bisect_right(primes, x // (m * p))
                counted += max(0, after_q - first_q)
                tuples.update((m, v, p, q) for q in primes[first_q:after_q])
    assert len(tuples) == counted
    assert good_inputs <= {m * p * q for m, _, p, q in tuples}

    # Recover both marked primes and the small and large factors for every d.
    for n, d in good_pairs:
        e = n // d
        p, q = max(factors[d]), max(factors[e])
        assert p > z and q > z and p != q
        m = n // (p * q)
        u = smooth_part(factors[d // p], y)
        v = d // (p * u)
        assert u <= case.small_cap and d == u * v * p and m % v == 0
        assert (m, v, p, q) in tuples

    if case == Case(3025, 35, 55, 2, 5, 4, 30, 4):
        assert {(2310, 42), (2310, 55)} <= good_pairs
        assert (30, 3, 7, 11) in tuples  # 42 = 7 * 2 * 3
        assert (30, 5, 11, 7) in tuples  # 55 = 11 * 1 * 5

    squares = {n for n in range(1, x + 1)
               if any(p > y and k >= 2 for p, k in factors[n].items())}
    assert squares == {n for p in primes if p > y
                       for n in range(p*p, x + 1, p*p)}
    assert len(squares) * y <= x
    return len({n for n, _ in raw}), len(good_pairs), len(good_inputs), counted


def check_prime_counts(x, y):
    """Verify the log-mass coefficients and moments under uniform n."""
    factors = [factor(n) for n in range(1, x + 1)]
    primes = [p for p in range(2, x + 1) if factors[p - 1] == {p: 1}]
    for p in primes:
        actual = sum(f.get(p, 0) for f in factors)
        powers, pk = 0, p
        while pk <= x:
            powers += x // pk
            pk *= p
        assert actual == powers and (p - 1) * actual <= x

    large_primes = [p for p in primes if p > y]
    counts = [sum(p > y for p in f) for f in factors]
    total = sum(x // p for p in large_primes)
    off_diagonal = sum(x // (p * q) for p, q in combinations(large_primes, 2))
    assert sum(counts) == total
    assert sum(w*w for w in counts) == total + 2 * off_diagonal
    mu = sum((Fraction(1, p) for p in large_primes), Fraction(0))
    second = sum((w - mu)**2 for w in counts) / x
    assert mu - Fraction(len(large_primes), x) <= Fraction(total, x) <= mu
    assert second <= mu * (1 + Fraction(2 * len(large_primes), x))

    z = Fraction(6, 5)
    exponential = sum(z**w for w in counts) / x
    expansion = sum((z - 1)**len(f) * (x // r) for r, f in enumerate(factors, 1)
                    if all(p > y and k == 1 for p, k in f.items())) / x
    upper = prod(1 + (z - 1) / p for p in large_primes)
    assert exponential == expansion <= upper


def check_rational_window(x, width):
    """Compare divisors of each n with marking multiples between exact cutoffs."""
    exponent = Fraction(1, 2) - width
    assert x >= 1 and 0 <= width < Fraction(1, 2)
    left_power = x**exponent.numerator
    direct = set()
    for n in range(1, x + 1):
        for k in range(1, isqrt(n) + 1):
            if n % k == 0:
                for d in {k, n // k}:
                    if d**exponent.denominator > left_power and d*d <= x:
                        direct.add((n, d))

    # For width=r/s the lower integer endpoint is floor(X^((s-2r)/(2s))).
    r, s = width.numerator, width.denominator
    upper = isqrt(x)
    lower_power = x**(s - 2*r)
    lower = max(d for d in range(1, upper + 1) if d**(2*s) <= lower_power)
    marked = {(n, d) for d in range(lower + 1, upper + 1) for n in range(d, x + 1, d)}
    assert direct == marked
    return lower, upper, len(direct), len({n for n, _ in direct})


def main():
    log_two_bound = Fraction(7, 10)
    assert 1 + log_two_bound + log_two_bound**2 / 2 + log_two_bound**3 / 6 > 2
    kappa_bound = Fraction(6, 5) * log_two_bound
    saving = Fraction(9, 10) - kappa_bound - 2 * Fraction(1, 50)
    assert saving == Fraction(1, 50)
    z = Fraction(6, 5)
    tail_saving = z * (2 * (z - 1) / (z + 1)) - (z - 1)
    assert tail_saving == Fraction(1, 55)
    print(f"Rational exponent savings: divisor choices {saving}, prime-count tail {tail_saving}")
    widths = [Fraction(v) for v in ("0", "1/64", "1/8", "1/6", "1/5", "1/3", "2/5")]
    for x in range(1, 81):
        for width in widths:
            check_rational_window(x, width)
    low, high, pairs, inputs = check_rational_window(64, Fraction(1, 6))
    assert (low, high, inputs) == (4, 8, 31)
    assert check_rational_window(256, Fraction(1, 8)) == (8, 16, 167, 112)
    print(f"Exact rational windows: {80 * len(widths)} cases; "
          f"X=64, (4,8]: {pairs} divisor pairs, {inputs} inputs; "
          "X=256, (8,16]: 167 pairs, 112 inputs")
    count = 0
    for x in (1, 2, 6, 15, 36, 64, 90, 128, 193):
        for y in sorted({1, 2, isqrt(x), x}):
            check_prime_counts(x, y)
            count += 1
    print(f"Exact prime-power counts, first, second and exponential moments: {count} cases")

    cases = [
        Case(36, 4, 6, 2, 2, 2, 2, 3),
        Case(256, 8, 16, 2, 3, 4, 6, 3),
        Case(3025, 35, 55, 2, 5, 4, 30, 4),
        Case(4096, 40, 64, 3, 7, 6, 16, 4),
        Case(10000, 85, 115, 5, 11, 12, 27, 5),
        Case(16384, 118, 128, 3, 7, 8, 16, 4),
        Case(100, 10, 10, 2, 3, 3, 5, 4),
        Case(256, 8, 16, 2, 3, 4, 6, 0),
    ]
    print("X (A,B] | window inputs | good divisor pairs | good inputs | marked tuples")
    for case in cases:
        counts = check_window(case)
        if case.lower < case.upper and case.prime_cap >= 2:
            assert counts[2] > 0
        print(f"{case.x} ({case.lower},{case.upper}] | " + " | ".join(map(str, counts)))


if __name__ == "__main__":
    main()
