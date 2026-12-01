"""Verify certificate lines with trial division and the scalar trace recurrence."""
import re
import sys
from math import isqrt
from pathlib import Path


def is_prime(value):
    return value > 1 and all(value % divisor for divisor in range(2, isqrt(value) + 1))


def trace_sum_mod(n, trace, modulus):
    previous, current = 2, trace
    total = 1
    for _ in range((n - 1) // 2):
        total = (total + current) % modulus
        previous, current = current, (trace * current - previous) % modulus
    return total


def main(paths):
    for name in paths:
        count = 0
        for line in Path(name).read_text().splitlines()[1:]:
            if " no certificate " in line:
                continue
            match = re.fullmatch(r"k=(\d+) n=(\d+) q=(\d+) v=(\d+)", line)
            if not match:
                raise ValueError(f"malformed certificate in {name}: {line}")
            k, n, prime, exponent = map(int, match.groups())
            if (
                k < 4
                or n != k * (k - 1) + 3
                or prime % n != n - 1
                or exponent < 1
                or not is_prime(n)
                or not is_prime(prime)
            ):
                raise ValueError(f"invalid parameters in {name}: {line}")
            power = prime**exponent
            residue = trace_sum_mod(n, k - 1, power * prime)
            if residue % power != 0 or residue == 0:
                raise ValueError(f"incorrect valuation in {name}: {line}")
            count += 1
        print(f"{name}: verified {count} valuations")


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("usage: verify.py LOG [LOG ...]")
    main(sys.argv[1:])
