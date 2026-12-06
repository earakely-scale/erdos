"""Exact checks for the balanced cyclic shift-2 tiling theorem.

Run with python3 -ISB from any directory. All Fourier tests use integers.
"""

from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from sidon_zeros import divisors, factor, mu, phi


def polynomial_quotient(coefficients, divisor):
    """Integer division by a monic polynomial, coefficients low to high."""
    work = list(coefficients)
    quotient = [0] * max(0, len(work) - len(divisor) + 1)
    for shift in reversed(range(len(quotient))):
        leading = work[shift + len(divisor) - 1]
        quotient[shift] = leading
        for i, value in enumerate(divisor):
            work[shift + i] -= leading * value
    return quotient, work[:len(divisor) - 1]


@cache
def cyclotomic(n):
    polynomial = [-1] + [0] * (n - 1) + [1]
    for d in divisors(n):
        if d < n:
            polynomial, remainder = polynomial_quotient(polynomial, cyclotomic(d))
            assert not any(remainder)
    return polynomial


@cache
def ramanujan(n):
    """Use divisor orthogonality, independently of the reduced-order formula."""
    return [sum(d * mu(n // d) for d in divisors(gcd(n, t))) for t in range(n)]


def spectrum_bound(N, n):
    return (N // n) * 2 ** (len(factor(n)) - 1)


def vanishes_at_order(points, n):
    polynomial = [0] * n
    for point in points:
        polynomial[point % n] += 1
    _, remainder = polynomial_quotient(polynomial, cyclotomic(n))
    return not any(remainder)


def signed_difference_mask(points, N):
    used = 0
    for a, b in combinations(points, 2):
        delta = (a - b) % N
        if 2 * delta == N:
            return None
        both = (1 << delta) | (1 << (N - delta))
        if both & used:
            return None
        used |= both
    return used


def centered_sidon_sets(N, k):
    for tail in combinations(range(1, N), k - 1):
        points = (0,) + tail
        differences = signed_difference_mask(points, N)
        if differences is not None:
            yield points, differences


def check_ramanujan_and_zeros():
    for n in range(2, 129):
        values = ramanujan(n)
        for t, value in enumerate(values):
            m = n // gcd(n, t)
            assert value * phi(m) == mu(m) * phi(n)
        assert sum(-v for v in values if v < 0) == phi(n) * spectrum_bound(n, n)

    sets = orders = zeros = boundary_zeros = 0
    for N in range(2, 25):
        dlist = [n for n in divisors(N) if n > 1]
        for k in range(1, N + 1):
            if k * (k - 1) > N - 1:
                break
            for A, _ in centered_sidon_sets(N, k):
                sets += 1
                for n in dlist:
                    values = ramanujan(n)
                    energy = sum(values[(a - b) % n] for a in A for b in A)
                    threshold = spectrum_bound(N, n)
                    assert energy >= phi(n) * (k - threshold)
                    vanishes = vanishes_at_order(A, n)
                    assert vanishes == (energy == 0)
                    assert not vanishes or k <= threshold
                    zeros += vanishes
                    boundary_zeros += vanishes and k == threshold
                    orders += 1
    assert boundary_zeros > 0
    print(f"Ramanujan sums through order 128; {sets} centered Sidon sets in Z_2 through Z_24, "
          f"{orders} order tests, {zeros} zero classes including {boundary_zeros} at equality")


def surviving_orders(N, primes):
    # A character of order n is trivial on the subgroup of order p iff n divides N/p.
    return [n for n in divisors(N) if all((N // p) % n != 0 for p in primes)]


def check_difference_operators():
    operators = 0
    for N in range(2, 61):
        primes = list(factor(N))
        for size in range(1, len(primes) + 1):
            for chosen in combinations(primes, size):
                # Coefficients of the product of (1 - z^(N/p)) modulo z^N - 1.
                vector = [1] + [0] * (N - 1)
                for p in chosen:
                    step = N // p
                    vector = [v - vector[(g - step) % N] for g, v in enumerate(vector)]
                assert vector[0] == 1 and vector.count(1) == vector.count(-1) == 2 ** (size - 1)
                actual = []
                for n in divisors(N):
                    _, remainder = polynomial_quotient(vector, cyclotomic(n))
                    if any(remainder):
                        actual.append(n)
                assert actual == surviving_orders(N, chosen)
                operators += 1
    print(f"{operators} mixed-difference operators checked by cyclotomic division through Z_60")


def check_old_exceptions():
    old = [int(s) for s in (HERE / "undecided_k.txt").read_text().split()]
    assert len(old) == len(set(old)) == 2526 and max(old) == 380380
    assert {2, 3, 4, 6} <= set(old)
    for k in old:
        if k in (2, 3):
            continue
        N = 3 * k * k
        primes = [3] if k == 6 else list(factor(k))
        expected = [27, 54, 108] if k == 6 else ([k * k] if k % 3 else []) + [N]
        surviving = surviving_orders(N, primes)
        assert surviving == expected
        assert k > 3 * 2 ** (len(primes) - 1)
        assert all(k > spectrum_bound(N, n) for n in surviving)
    for k, primes in [(4, [2]), (6, [3])]:
        N = 3 * k * k
        print(f"k={k}: surviving orders and nonvanishing thresholds "
              f"{[(n, spectrum_bound(N, n)) for n in surviving_orders(N, primes)]}")
    print(f"All {len(old)} old exceptions accounted for; largest k={max(old)}")


def rotate(mask, shift, N):
    """Translate a subset of Z_N encoded as an N-bit integer."""
    shift %= N
    return ((mask << shift) & ((1 << N) - 1)) | (mask >> (N - shift))


def check_tiling_examples():
    # The first is the boundary k=1. In the second, only the internal Sidon test for Y fails.
    for N, A, X, Y in [(3, [0], [1], [0]), (12, [0, 3], [1, 8], [0, 6])]:
        values = [(x - a) % N for x in X for a in A]
        values.extend((a - x) % N for a in A for x in X)
        values.extend((y - a) % N for y in Y for a in A)
        assert sorted(values) == list(range(N)) and set(X).isdisjoint(Y)
        da, dx = signed_difference_mask(A, N), signed_difference_mask(X, N)
        assert da is not None and dx is not None and not (da & dx)
        assert (signed_difference_mask(Y, N) is None) == (N == 12)


def check_symmetric_pairs(k, expected_sets, expected_disjoint):
    """Count the necessary pairs (A,Y) after translating their unique common point to zero."""
    N = 3 * k * k
    candidates = list(centered_sidon_sets(N, k))
    units = [u for u in range(1, N) if gcd(u, N) == 1]
    seen = set()
    disjoint_pairs = symmetric_pairs = 0
    zero_counts = {n: 0 for n in divisors(N) if n > 1}
    for A, da in candidates:
        if A in seen:
            continue
        orbit = {tuple(sorted(u * a % N for a in A)) for u in units}
        seen.update(orbit)
        for n in zero_counts:
            if vanishes_at_order(A, n):
                zero_counts[n] += len(orbit)
        positive = sum(1 << a for a in A)
        negative = sum(1 << (-a % N) for a in A)
        minus_a = [rotate(negative, t, N) for t in range(N)]
        a_minus = [rotate(positive, -t, N) for t in range(N)]
        for Y, dy in candidates:
            if da & dy:
                continue
            disjoint_pairs += len(orbit)
            ya = ay = 0
            for y in Y:
                ya |= minus_a[y]
                ay |= a_minus[y]
            assert ya.bit_count() == k * k and ya & 1
            if ya == ay:
                symmetric_pairs += len(orbit)
    assert len(seen) == len(candidates)
    print(f"k={k} in Z_{N}: {len(candidates)} centered Sidon A, {disjoint_pairs} ordered "
          f"centered (A,Y) with disjoint internal differences, {symmetric_pairs} with Y-A=A-Y")
    assert len(candidates) == expected_sets and disjoint_pairs == expected_disjoint
    assert symmetric_pairs == int(k == 1)
    if k in (3, 4):
        print(f"  centered Sidon A with a zero at each order: {zero_counts}")
        if k == 3:
            assert zero_counts == {3: 54, 9: 0, 27: 0}
        else:
            assert zero_counts[16] == zero_counts[48] == 0


def main():
    check_tiling_examples()
    check_ramanujan_and_zeros()
    check_difference_operators()
    for k, centered, disjoint in [(1, 1, 1), (2, 10, 80), (3, 288, 33_696),
                                  (4, 9_920, 10_214_400)]:
        check_symmetric_pairs(k, centered, disjoint)
    check_old_exceptions()


if __name__ == "__main__":
    main()
