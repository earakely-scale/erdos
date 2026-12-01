"""Check the search logs using unordered sums and small exhaustive searches."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path


HERE = Path(__file__).resolve().parent
REFERENCE = {
    16: (5, 5, 4),
    22: (5, 6, 5),
    28: (6, 7, 6),
    34: (7, 7, 6),
    40: (7, 8, 7),
    46: (8, 9, 7),
    52: (8, 9, 8),
    58: (9, 10, 8),
    64: (9, 10, 8),
    70: (9, 10, 9),
}


def sidon(values):
    seen = set()
    for x, y in combinations_with_replacement(values, 2):
        total = x + y
        if total in seen:
            return False
        seen.add(total)
    return True


def interval_valid(values):
    if not sidon(values):
        return False
    members = set(values)
    return all(x + y + z not in members
               for x, y, z in combinations_with_replacement(values, 3))


def cyclic_valid(values, n):
    used = set()
    for x, y in combinations_with_replacement(values, 2):
        total = (x + y) % n
        if total:
            if total in used:
                return False
            used.add(total)
    return True


def interval_max(n, predicate):
    for size in range(1, n + 1):
        if not any(predicate(v) for v in combinations(range(1, n + 1), size)):
            return size - 1
    return n


def cyclic_max(n):
    orbits = [{i, -i % n} for i in range(n // 2 + 1)]
    best = 0
    for size in range(len(orbits) + 1):
        for selected in combinations(orbits, size):
            values = sorted(set().union(*selected))
            if len(values) > best and cyclic_valid(values, n):
                best = len(values)
    return best


def main():
    interval = {}
    lines = (HERE / "interval.log").read_text().splitlines()
    for expected, line in enumerate(lines, 1):
        n, size, ordinary, baseline, *values = map(int, line.split())
        assert n == expected
        assert len(values) == size and values == sorted(set(values))
        assert all(1 <= x <= n for x in values)
        assert interval_valid(values), (n, values)
        if n in REFERENCE:
            assert (size, ordinary, baseline) == REFERENCE[n], n
        interval[n] = (size, ordinary, baseline)
        assert baseline == interval[n - n // 3][1], n
        assert baseline <= size <= ordinary, n
    assert REFERENCE.keys() <= interval.keys()
    given_witness = (1, 17, 27, 39, 46, 54, 59, 60, 63)
    assert len(given_witness) == interval[64][0] and interval_valid(given_witness)
    interval_sample = [*range(1, 13), 16, 22, 28]
    for n in interval_sample:
        assert interval[n][0] == interval_max(n, interval_valid), n
        assert interval[n][1] == interval_max(n, sidon), n
        assert interval[n][2] == interval_max(n - n // 3, sidon), n
    # The task gave 8 for the M=46 interval baseline. Its width is 31.
    # For this separate exhaustive check, translate the minimum to 1.
    width = 31
    lower = (1, 2, 5, 11, 19, 24, 26)
    assert len(lower) == 7 and max(lower) <= width and sidon(lower)
    assert not any(sidon((1, *rest)) for rest in combinations(range(2, width + 1), 7))
    assert interval[46][2] == 7
    print("Independent M=46 baseline check: exactly 7")
    print(f"Interval witnesses checked through M={len(interval)}")
    print(f"Independent interval maxima checked at {interval_sample}")

    cyclic = {}
    lines = (HERE / "cyclic.log").read_text().splitlines()
    for expected, line in enumerate(lines, 1):
        n, size, *values = map(int, line.split())
        assert n == expected
        assert len(values) == size and values == sorted(set(values))
        assert all(0 <= x < n for x in values)
        assert {-x % n for x in values} == set(values)
        assert cyclic_valid(values, n), (n, values)
        # Check the ordinary integer sums of each unrolled witness directly.
        seen = set()
        repeated = set()
        for x, y in combinations_with_replacement(values, 2):
            if x + y in seen:
                repeated.add(x + y)
            seen.add(x + y)
        assert repeated <= {n}, (n, repeated)
        if n == 150:
            assert size == 15 and repeated == {150}
        cyclic[n] = size
    assert len(cyclic) == 150
    cyclic_sample = [*range(1, 17), 23, 28, 31, 32, 40]
    for n in cyclic_sample:
        assert cyclic[n] == cyclic_max(n), n
    print("Cyclic witnesses and their unrollings checked through n=150")
    print(f"Independent cyclic maxima checked at {cyclic_sample}")

    gaps = Counter(size - base for size, _, base in interval.values())
    print(f"Interval gap histogram (gap, number of widths): {sorted(gaps.items())}")
    exceptions = [n for n, size in cyclic.items() if 3 * size**2 <= 4 * n]
    print(f"Cyclic sizes > 2*sqrt(n/3) at {len(cyclic) - len(exceptions)} moduli")
    print(f"Exceptions: {exceptions}")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
