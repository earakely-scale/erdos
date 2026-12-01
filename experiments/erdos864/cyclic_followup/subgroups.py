"""Exact search of one or two multiplicative cosets with optional zero."""

import argparse
from functools import cache
from math import isqrt


def primes_up_to(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            square = p * p
            prime[square::p] = b"\x00" * ((limit - square) // p + 1)
    return prime


@cache
def prime_factors(value):
    factors = []
    for divisor in range(2, isqrt(value) + 1):
        if divisor * divisor > value:
            break
        if value % divisor == 0:
            factors.append(divisor)
            while value % divisor == 0:
                value //= divisor
    if value > 1:
        factors.append(value)
    return factors


def subgroup_generator(p, k, index):
    for a in range(2, p):
        generator = pow(a, index, p)
        if all(pow(generator, k // factor, p) != 1 for factor in prime_factors(k)):
            return generator
    raise AssertionError((p, k))


def sum_cosets(p, k, generator):
    """Return the nonzero sum cosets, or None if two ratio classes collide."""
    occupied = set()
    ratio = 1
    for _ in range((k + 1) // 2):
        coset = pow(1 + ratio, k, p)
        if coset in occupied:
            return None
        occupied.add(coset)
        ratio = ratio * generator % p
    return occupied


def two_coset_sums(p, k, index, generator, occupied):
    primitive = subgroup_generator(p, p - 1, 1)
    ratios = [1]
    for _ in range(1, k):
        ratios.append(ratios[-1] * generator % p)

    a = 1
    # Swapping the two cosets and rescaling interchanges j and index - j.
    for _ in range(index // 2):
        a = a * primitive % p
        tag = pow(a, k, p)
        shifted = {value * tag % p for value in occupied}
        if not occupied.isdisjoint(shifted):
            continue
        sums = occupied | shifted
        for ratio in ratios:
            value = pow(1 + a * ratio, k, p)
            if value in sums:
                break
            sums.add(value)
        else:
            yield a, tag, sums


def exceeds_baseline(p, size):
    return 3 * size**2 > 4 * p


def search(limit, copies, prime):
    tested = [0, 0]
    hits = []
    for k in range(2, isqrt(2 * (limit - 1)) // copies + 1, 2):
        size = copies * k
        # p = 1 + k*index. The counting bound for the set without zero
        # and the baseline cutoff for the larger set enclose both ranges.
        min_index = size**2 // (2 * k)
        max_p = min(limit, (3 * (size + 1)**2 - 1) // 4)
        for index in range(min_index, (max_p - 1) // k + 1):
            p = 1 + k * index
            if not prime[p]:
                continue
            without_zero = exceeds_baseline(p, size)
            with_zero = exceeds_baseline(p, size + 1) and (size + 1)**2 - 1 <= 2 * (p - 1)
            if not (without_zero or with_zero):
                continue
            tested[0] += without_zero
            tested[1] += with_zero
            generator = subgroup_generator(p, k, index)
            occupied = sum_cosets(p, k, generator)
            if occupied is None:
                continue
            options = ([(0, 1, occupied)] if copies == 1 else
                       two_coset_sums(p, k, index, generator, occupied))
            for a, tag, sums in options:
                if without_zero:
                    hits.append((p, size, k, generator, a))
                if with_zero and sums.isdisjoint({1, tag}):
                    hits.append((p, size + 1, k, generator, a))
    return tested, sorted(hits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    if args.limit < 3:
        parser.error("the limit must be at least 3")
    prime = primes_up_to(args.limit)
    print(f"Odd prime moduli through {args.limit}")
    for copies in (1, 2):
        tested, hits = search(args.limit, copies, prime)
        print(f"Cosets: {copies}")
        print(f"(p, subgroup_size) candidates without and with zero: {tested}")
        print("p size subgroup_size generator second_coset")
        for row in hits:
            print(*row)


if __name__ == "__main__":
    main()
