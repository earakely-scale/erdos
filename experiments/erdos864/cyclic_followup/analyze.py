"""Check witnesses independently and describe the finite tables."""

import argparse
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations_with_replacement
from math import gcd, isqrt, sqrt
from pathlib import Path
from statistics import mean
import sys

from crt5 import unroll, witness

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import cyclic_valid  # reuse the accepted direct unordered-sum checker


def read_cyclic(path):
    rows = {}
    for line in path.read_text().splitlines():
        n, size, *values = map(int, line.split())
        assert n not in rows
        assert size == len(values) and values == sorted(set(values)), (n, values)
        assert all(0 <= x < n for x in values)
        assert {-x % n for x in values} == set(values), (n, values)
        assert cyclic_valid(values, n), (n, values)
        seen = set()
        for x, y in combinations_with_replacement(values, 2):
            assert x + y == n or x + y not in seen, (n, values)
            seen.add(x + y)
        rows[n] = values
    return rows


def gap(n, size):
    return size - 2 * sqrt(n / 3)


def compare_gaps(first, second):
    n, size = first
    m, other_size = second
    if n > m:
        return -compare_gaps(second, first)
    if n == m:
        return (size > other_size) - (size < other_size)
    if size >= other_size:
        return 1
    # The sign is that of 2*(sqrt(m)-sqrt(n))/sqrt(3) - (other_size-size).
    # Squaring these positive terms yields left - 8*sqrt(n*m).
    left = 4 * (m + n) - 3 * (other_size - size)**2
    if left <= 0:
        return -1
    return (left**2 > 64 * n * m) - (left**2 < 64 * n * m)


def fit(rows):
    x = [sqrt(n) for n, _ in rows]
    y = [gap(n, size) for n, size in rows]
    x_mean, y_mean = mean(x), mean(y)
    slope = sum((a - x_mean) * (b - y_mean) for a, b in zip(x, y))
    slope /= sum((a - x_mean) ** 2 for a in x)
    return y_mean - slope * x_mean, slope


def report_extrema(table):
    rows = [(n, len(values)) for n, values in table.items()]
    print("range count above mean_gap mean_size_over_sqrt_n fit_intercept fit_slope")
    groups = [rows[i:i+50] for i in range(0, len(rows), 50)]
    groups.append(rows[150:])
    for group in groups:
        if len(group) < 2:
            continue
        first, last = group[0][0], group[-1][0]
        above = sum(3 * size**2 > 4 * n for n, size in group)
        average_gap = mean(gap(n, size) for n, size in group)
        normalized = mean(size / sqrt(n) for n, size in group)
        intercept, slope = fit(group)
        print(f"{first}-{last} {len(group)} {above} {average_gap:.4f} "
              f"{normalized:.4f} {intercept:.4f} {slope:.4f}")
    extension = rows[150:]
    below = [(n, size) for n, size in extension if 3 * size**2 <= 4 * n]
    greatest_gap = max(extension, key=cmp_to_key(compare_gaps))
    greatest_ratio = max(extension, key=lambda row: Fraction(row[1]**2, row[0]))
    print(f"Extension at or below baseline (n, size): {below}")
    print(f"Greatest extension gap: {greatest_gap}, gap={gap(*greatest_gap):.4f}")
    print(f"Greatest extension ratio: {greatest_ratio}, "
          f"ratio={greatest_ratio[1] / sqrt(greatest_ratio[0]):.4f}")


def report_stabilizers(table):
    print("Extension witnesses with a unit stabilizer larger than {1, -1}:")
    print("n size stabilizer_order orbit_count_including_fixed_points")
    for n, values in table.items():
        if n <= 150:
            continue
        points = set(values)
        stabilizer = [u for u in range(1, n) if gcd(u, n) == 1
                      and {u * x % n for x in points} == points]
        if len(stabilizer) > 2:
            remaining = points.copy()
            orbits = 0
            while remaining:
                x = min(remaining)
                remaining.difference_update(u * x % n for u in stabilizer)
                orbits += 1
            print(n, len(values), len(stabilizer), orbits)
    mod3 = [(n // 3, values) for n, values in table.items() if n > 150 and n % 3 == 0]
    counts = [sum(len({x % 3 for x in values}) == s for _, values in mod3)
              for s in (1, 2, 3)]
    print(f"Extension witnesses at 3 | n by number of residue classes used: {counts}")
    # One occupied class must be the kernel. Two must be opposite,
    # and each is a Sidon fiber of size at most (1 + sqrt(4*m - 3))/2.
    forced = sum(len(values) > max(isqrt(2 * m), 2 * ((1 + isqrt(4 * m - 3)) // 2))
                 for m, values in mod3)
    print(f"Moduli in this range where every maximum uses all three classes: {forced}")


def is_prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, isqrt(n) + 1))


def result_rows(path):
    for line in path.read_text().splitlines():
        if line and line[0].isdigit():
            yield tuple(map(int, line.split()))


def read_coset_hits(path, table):
    seen = set()
    for p, size, k, generator, second in result_rows(path):
        assert p % 2 and is_prime(p)
        subgroup = {pow(generator, i, p) for i in range(k)}
        assert len(subgroup) == k and pow(generator, k, p) == 1
        values = subgroup.copy()
        copies = 1
        if second:
            other = {second * x % p for x in subgroup}
            assert values.isdisjoint(other)
            values.update(other)
            copies = 2
        if len(values) < size:
            values.add(0)
        assert len(values) == size and 3 * size**2 > 4 * p
        assert {-x % p for x in values} == values
        assert cyclic_valid(sorted(values), p), (p, size, k, generator, second)
        if p in table:
            assert size <= len(table[p]), (p, size)
        seen.add((p, size, k, copies))
    return seen


def brute_coset_sizes(limit):
    """Check small-prime hit sizes without the ratio-class test."""
    hits = set()
    for p in range(3, limit + 1, 2):
        if not is_prime(p):
            continue
        for k in range(2, isqrt(2 * (p - 1)) + 1, 2):
            if (p - 1) % k:
                continue
            subgroup = {x for x in range(1, p) if pow(x, k, p) == 1}
            cosets = {frozenset(a * x % p for x in subgroup)
                      for a in range(1, p) if a not in subgroup}
            options = [(subgroup, 1)] + [(subgroup | coset, 2) for coset in cosets]
            for values, copies in options:
                for candidate in (values, values | {0}):
                    size = len(candidate)
                    if 3 * size**2 > 4 * p and cyclic_valid(sorted(candidate), p):
                        hits.add((p, size, k, copies))
    return hits


def check_crt5(path, table):
    seen = set()
    for p, size, order, generator, second, mask in result_rows(path):
        assert p != 5 and p % 2 and is_prime(p)
        assert order >= 3 and order % 2 and pow(generator, order, p) == 1
        values = witness(p, order, generator, second, mask)
        n = 5 * p
        assert len(values) == size == len(set(values)) and 3 * size**2 > 4 * n
        assert {-x % n for x in values} == set(values) and cyclic_valid(values, n)
        if n in table:
            assert size <= len(table[n])
        seen.add((p, size, order, mask))

    brute = set()
    vertical_sets = []
    for mask in range(32):
        t = [x for x in range(5) if mask & (1 << x)]
        if {-x % 5 for x in t} == set(t) and cyclic_valid(t, 5):
            vertical_sets.append((mask, [(x, 0) for x in t]))
    for p in range(7, 152, 2):
        if not is_prime(p):
            continue
        n = 5 * p
        for order in range(3, isqrt(2 * (n - 1)) // 4 + 1, 2):
            if (p - 1) % order:
                continue
            subgroup = [x for x in range(1, p) if pow(x, order, p) == 1]
            for a in range(1, p):
                inside = ([(1, x) for x in subgroup] + [(4, -x % p) for x in subgroup]
                          + [(2, a * x % p) for x in subgroup]
                          + [(3, -a * x % p) for x in subgroup])
                for mask, vertical in vertical_sets:
                    size = len(inside) + len(vertical)
                    if 3 * size**2 > 4 * n and cyclic_valid(unroll(p, inside + vertical), n):
                        brute.add((p, size, order, mask))
    assert {row for row in seen if row[0] <= 151} == brute


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", type=Path,
                        help="optional rows computed by the original solver above n=150")
    args = parser.parse_args()
    table = read_cyclic(HERE / "cyclic.log")
    assert list(table) == list(range(1, max(table) + 1)) and len(table) >= 280
    reference = read_cyclic(HERE.parent / "cyclic.log")
    assert len(reference) == 150
    assert all(len(table[n]) == len(values) for n, values in reference.items())
    print(f"Direct witness checks through n={max(table)} and original maxima through n=150 passed")
    if args.independent:
        independent = read_cyclic(args.independent)
        assert independent
        assert all(len(table[n]) == len(values) for n, values in independent.items())
        print(f"Extra original-solver checks passed at {len(independent)} moduli "
              f"from {min(independent)} through {max(independent)}")
    coset_sizes = read_coset_hits(HERE / "subgroups.log", table)
    assert {row for row in coset_sizes if row[0] <= 191} == brute_coset_sizes(191)
    print("Direct checks passed for all logged coset witnesses and all hit sizes through p=191")
    check_crt5(HERE / "crt5.log", table)
    print("Direct checks passed for all logged CRT witnesses and all hit sizes through p=151")
    report_extrema(table)
    report_stabilizers(table)


if __name__ == "__main__":
    main()
