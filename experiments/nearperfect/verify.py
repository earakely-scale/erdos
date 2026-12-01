"""Check every witness and independently enumerate k <= 6."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path


def missing_pair(n, marks):
    """Return the smaller missing residue, or None if a difference repeats."""
    differences = set()
    for a, b in combinations(marks, 2):
        difference = (a - b) % n
        if difference in differences:
            return None
        differences.add(difference)
        differences.add(n - difference)
    missing = set(range(1, n)) - differences
    assert len(missing) == 2
    return min(missing)


def check_search_log():
    counts = {}
    log = Path(__file__).with_name("search.log")
    for line in log.read_text().splitlines():
        row = dict(field.split("=") for field in line.split())
        k, n, d, count = (
            int(row[key]) for key in ("k", "n", "d", "anchored_sets")
        )
        assert n == k * (k - 1) + 3 and 0 < d < n and n % d == 0
        assert (k, d) not in counts
        counts[k, d] = count
        assert (count > 0) == ("witness" in row)
        if count:
            marks = tuple(map(int, row["witness"].split(",")))
            assert len(marks) == len(set(marks)) == k
            assert all(0 <= mark < n for mark in marks)
            assert 0 in marks and (k == 1 or (2 if d == 1 else 1) in marks)
            assert missing_pair(n, marks) == d

    expected_cases = {
        (k, d)
        for k in range(1, 12)
        for n in (k * (k - 1) + 3,)
        for d in range(1, n)
        if n % d == 0
    }
    assert counts.keys() == expected_cases
    for k in range(1, 7):
        n = k * (k - 1) + 3
        actual = Counter()
        for rest in combinations(range(1, n), k - 1):
            d = missing_pair(n, (0, *rest))
            if d is not None:
                actual[gcd(n, d)] += 1
        for g in range(1, n):
            if n % g == 0:
                missing_pairs = sum(
                    gcd(n, d) == g for d in range(1, (n + 1) // 2)
                )
                assert actual[g] == counts[k, g] * k * missing_pairs
        print(f"k={k} independently checked, sets containing 0={sum(actual.values())}")
    print("All logged witnesses verified.")


def is_prime(n):
    return n >= 2 and all(n % a != 0 for a in range(2, isqrt(n) + 1))


def trace_polynomial(m, t, modulus):
    previous, current = 2, t
    total = 1
    for _ in range((m - 1) // 2):
        total = (total + current) % modulus
        previous, current = current, (t * current - previous) % modulus
    return total


if __name__ == "__main__":
    check_search_log()
    k, m, p = 26, 653, 15671
    assert m == k * (k - 1) + 3 and is_prime(m) and is_prime(p)
    assert (p + 1) % m == 0
    remainder = trace_polynomial(m, k - 1, p * p)
    assert remainder == 225 * p
    print(f"k={k}, m={m}, p={p}, trace polynomial modulo p^2={remainder}")
