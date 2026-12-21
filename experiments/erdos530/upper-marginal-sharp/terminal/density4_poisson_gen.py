#!/usr/bin/env python3
"""Exact factorial moments and the sharpened DENSITY4_TAIL Theorem 3 table."""
import math
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from density4_tail import joint


def check_size(P):
    """Compare the actual moments with uniform cutting and with powers of the mean."""
    points = orders = strict = 0
    for delta in range(1, P):
        edges = P - delta
        for w, row in enumerate(joint(P, delta)):
            total = math.comb(P, w)
            assert sum(row.values()) == total
            if w <= 1:
                assert row == {0: total}
                continue
            points += 1
            mean = Fraction(edges * w * (w - 1), P * (P - 1))
            assert sum(a * count for a, count in row.items()) * mean.denominator == total * mean.numerator
            assert max(row) <= min(edges, w - 1)
            for m in range(2, max(row) + 1):
                raw = sum(count * math.perm(a, m) for a, count in row.items() if a >= m)
                cut_num = math.perm(edges, m) * math.perm(w, m) * math.perm(w - 1, m)
                cut_den = math.perm(P - 1, m) * math.perm(P, m)
                left, middle = raw * cut_den, total * cut_num
                assert left <= middle, ("balanced vs cut", P, w, delta, m)
                assert cut_num * mean.denominator ** m <= cut_den * mean.numerator ** m, (
                    "cut vs Poisson", P, w, delta, m)
                if delta == 1:
                    assert left == middle
                strict += left < middle
                orders += 1
    return points, orders, strict


def chernoff_ceiling(k, w, theta, H, b):
    """Certify ceil(e * w(w-1)H/theta * (36kw²)^(b/theta))."""
    factor = Fraction(w * (w - 1) * H, theta)
    n = 36 * k * w * w
    candidate = math.ceil(math.e * float(factor) * n ** (b / theta))
    # The tail after 1/20! is positive and smaller than 1/20!.
    lower = sum(Fraction(1, math.factorial(i)) for i in range(21))
    upper = lower + Fraction(1, math.factorial(20))
    assert (candidate - 1) ** theta < (lower * factor) ** theta * n ** b
    assert (upper * factor) ** theta * n ** b <= candidate ** theta
    return candidate


def table():
    print("Theorem 3: integer sufficient P and rounded P/T, theta=T/2, w=T-3")
    print(" L    T    w   k      P_Markov   P_general   P_no6   general/T   no6/T")
    for L in (4, 6, 8, 10, 16, 32):
        T = L ** 2
        w, theta = T - 3, T // 2
        for k in (2, 4, 8, 64):
            H = 6 * (k - 1)
            markov = math.ceil(Fraction(36 * k * w ** 2 * w * (w - 1) * H, theta))
            general = min(markov, chernoff_ceiling(k, w, theta, H, 6))
            no6 = chernoff_ceiling(k, w, theta, k - 1, 1)
            print(f"{L:2d} {T:4d} {w:4d} {k:3d} {markov:13d} {general:11d}"
                  f" {no6:7d} {general / T:11.4f} {no6 / T:7.4f}")


def main():
    print("Exact chain distributions: every 1 <= delta < P, 2 <= w <= P.")
    print("Orders 2 through max N; higher orders vanish. Strict counts compare with random cuts.")
    for start, end in ((2, 60), (61, 70), (71, 80)):
        totals = [0, 0, 0]
        for P in range(start, end + 1):
            for i, count in enumerate(check_size(P)):
                totals[i] += count
        print(f"P={start}..{end}: points={totals[0]}, orders={totals[1]}, strict={totals[2]}, failures=0")
    table()


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable the exact checks.")
    main()
