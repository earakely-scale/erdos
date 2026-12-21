"""Exact dyadic prime counts for DENSITY4_HOSTM_PRIMES.md."""
from bisect import bisect_right
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from density4_hostm import primes_upto


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    limit = 4_000_000
    prefix_end = 2_197_512
    uniform_k = 146_502
    primes = primes_upto(2 * limit)

    def count(x):
        return bisect_right(primes, 2 * x) - bisect_right(primes, x)

    # Each common interval (b, 2a] is contained in (x, 2x] for a <= x <= b.
    print("small-range certificate: a b primes_in_(b,2a]")
    a = 15
    for b in (22, 36, 60, 90, 136, 196, 276, 299):
        common = bisect_right(primes, 2 * a) - bisect_right(primes, b)
        assert 15 * common >= b
        print(a, b, common)
        a = b + 1

    # The largest admissible k at x is min(floor(x/15), uniform_k).
    # Track maximal consecutive runs satisfying the stronger ceiling test.
    runs = []
    run_start = None
    min_x = 34
    min_count = count(min_x)
    first_bad_multiple = None
    for x in range(15, limit + 1):
        d = count(x)
        assert d >= min(x // 15, uniform_k), (x, d)
        if x < 34:
            continue
        if x <= prefix_end:
            assert 15 * d >= x, (x, d)
            if d * min_x < min_count * x:
                min_count, min_x = d, x
        if 15 * d >= x:
            if run_start is None:
                run_start = x
        else:
            if run_start is not None:
                runs.append((run_start, x - 1))
                run_start = None
            if x % 15 == 0 and first_bad_multiple is None:
                first_bad_multiple = x
    assert run_start is None
    assert runs[0] == (34, prefix_end)
    assert runs[-1][1] == 2_202_900 and runs[-1][1] % 15 == 0
    assert min_x == prefix_end and min_count == 146_501
    assert first_bad_multiple == 15 * (uniform_k + 1)
    assert count(first_bad_multiple) == uniform_k

    print(f"checked uniform k <= {uniform_k} for 15 <= X <= {limit}")
    print(f"minimum 15*D(X)/X on [34,{prefix_end}]: "
          f"{Fraction(15 * min_count, min_x)} at X={min_x}")
    print("endpoints: X pi(X) pi(2X) D(X) ceil(X/15)")
    last_success = runs[-1][1]
    for x in (prefix_end, prefix_end + 1, first_bad_multiple,
              last_success, last_success + 15):
        print(x, bisect_right(primes, x), bisect_right(primes, 2 * x),
              count(x), (x + 14) // 15)
    print(f"all {len(runs)} maximal successful intervals on [34,{limit}] (inclusive):")
    for lo, hi in runs:
        print(lo, hi)


if __name__ == "__main__":
    main()
