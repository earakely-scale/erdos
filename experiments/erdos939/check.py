#!/usr/bin/env python3
"""Cross-check the search with the canonical fourth-power decomposition."""

import argparse
from math import gcd, isqrt
from subprocess import check_output


def primes_through(limit):
    composite = bytearray(limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not composite[p]:
            composite[p * p :: p] = b"\x01" * ((limit - p * p) // p + 1)
    return [p for p in range(2, limit + 1) if not composite[p]]


def cores(limit):
    root = 1
    while (root + 1) ** 5 <= limit:
        root += 1
    prime_powers = [(p**5, p**6, p**7) for p in primes_through(root)]

    def visit(first, core):
        yield core
        for i in range(first, len(prime_powers)):
            powers = prime_powers[i]
            if core * powers[0] > limit:
                break
            for power in powers:
                if core * power > limit:
                    break
                yield from visit(i + 1, core * power)

    yield from visit(0, 1)


def count_by_parity(limit):
    odds = evens = 0
    for core in cores(limit):
        multipliers = isqrt(isqrt(limit // core))
        odd_multipliers = (multipliers + 1) // 2 if core % 2 else 0
        odds += odd_multipliers
        evens += multipliers - odd_multipliers
    return odds, evens


def brute_force(bound, lower):
    limit = 2 * bound
    values = {
        core * multiplier**4
        for core in cores(limit)
        for multiplier in range(1, isqrt(isqrt(limit // core)) + 1)
    }
    summands = sorted(value for value in values if value <= bound)
    triples = set()
    matches = [0, 0]
    for i, a in enumerate(summands):
        for j in range(i + 1, len(summands)):
            b = summands[j]
            if b > lower and (a % 2 or b % 2) and a + b in values:
                common = gcd(a, b)
                if gcd(common, 3 * 5 * 7 * 11) != 1:
                    continue
                matches[(a + b) % 2 == 0] += 1
                if common == 1:
                    triples.add((a, b, a + b))
    return sum(value % 2 for value in values), len(values), matches, triples


def check_small(executable):
    ranges = [(bound, 0) for bound in (1, 8, 15, 16, 81, 10**6, 10**10, 10**12)]
    ranges += [(10**10, 79**4), (10**12, 10**11)]
    match_totals = [0, 0]
    for bound, lower in ranges:
        odds, total, matches, triples = brute_force(bound, lower)
        match_totals = [x + y for x, y in zip(match_totals, matches)]
        expected = {
            f"lower {lower}",
            f"bound {bound}",
            f"odd {odds}",
            f"even {total - odds}",
            f"even summand matches {matches[0]}",
            f"even sum matches {matches[1]}",
            f"solutions {len(triples)}",
            *(f"solution {a} {b} {c}" for a, b, c in triples),
        }
        arguments = [executable, str(bound)]
        if lower:
            arguments.append(str(lower))
        output = check_output(arguments, text=True).splitlines()
        if len(output) != len(expected) or set(output) != expected:
            raise SystemExit(f"search disagrees with direct scan at L={lower}, B={bound}")
        if count_by_parity(2 * bound) != (odds, total - odds):
            raise SystemExit(f"counts disagree at B={bound}")
    if min(match_totals) == 0:
        raise SystemExit("direct scans must exercise both parity cases")
    print(f"direct scans agree through B=10^12, match totals={match_totals}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", help="path to the compiled C++ search")
    parser.add_argument("--bound", type=int, default=10**20)
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("bound must be positive")
    check_small(args.executable)
    odds, evens = count_by_parity(2 * args.bound)
    print(f"B={args.bound}: independent counts odd={odds} even={evens}")


if __name__ == "__main__":
    main()
