"""Search for odd valuations of F_n(k-1) at primes q = -1 mod n."""
import argparse
from math import isqrt


def primes_through(bound):
    flags = bytearray(b"\1") * (bound + 1)
    flags[:2] = b"\0" * min(2, len(flags))
    for prime in range(2, isqrt(bound) + 1):
        if flags[prime]:
            start = prime * prime
            flags[start::prime] = b"\0" * (1 + (bound - start) // prime)
    return [prime for prime, flag in enumerate(flags) if flag]


def is_prime(value, trial_primes):
    if value < 2:
        return False
    for prime in trial_primes:
        if prime * prime > value:
            break
        if value % prime == 0:
            return False
    return True


def candidate_primes(n, lower, upper, trial_primes):
    """Sieve q = 2*n*j - 1 (j >= 1) in the given interval."""
    step = 2 * n
    first_index = max(1, (lower + step) // step)
    last_index = (upper + 1) // step
    if first_index > last_index:
        return
    offsets = [
        (prime, pow(step, -1, prime))
        for prime in trial_primes
        if step % prime != 0
    ]
    block_size = 1_000_000
    for start in range(first_index, last_index + 1, block_size):
        end = min(last_index, start + block_size - 1)
        flags = bytearray(b"\1") * (end - start + 1)
        for prime, residue in offsets:
            if prime * prime > step * end - 1:
                break
            # Start at q >= prime**2, so the prime itself survives.
            lower_index = max(start, (prime * prime + step) // step)
            index = lower_index + (residue - lower_index) % prime
            if index <= end:
                flags[index - start::prime] = b"\0" * (1 + (end - index) // prime)
        for index, flag in enumerate(flags, start):
            if flag:
                yield step * index - 1


def root_power(exponent, trace, modulus):
    """Return the coefficients (a, b) of x**exponent = a + b*x."""
    constant, linear = 1, 0
    for bit in bin(exponent)[2:]:
        square = linear * linear
        constant, linear = (
            (constant * constant - square) % modulus,
            (2 * constant * linear + trace * square) % modulus,
        )
        if bit == "1":
            constant, linear = -linear % modulus, (constant + trace * linear) % modulus
    return constant, linear


def valuation(n, trace, prime):
    exponent, modulus = 0, prime
    while root_power(n, trace, modulus) == (1, 0):
        exponent += 1
        modulus *= prime
    return exponent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k_min", type=int)
    parser.add_argument("k_max", type=int)
    parser.add_argument("bound", type=int)
    parser.add_argument("--min-prime", type=int, default=2)
    args = parser.parse_args()
    if not (4 <= args.k_min <= args.k_max and 2 <= args.min_prime <= args.bound):
        parser.error("require 4 <= k_min <= k_max and 2 <= min-prime <= bound")
    largest_n = args.k_max * (args.k_max - 1) + 3
    trial_primes = primes_through(isqrt(max(args.bound, largest_n)))
    print(f"k={args.k_min}..{args.k_max} q={args.min_prime}..{args.bound}", flush=True)
    for k in range(args.k_min, args.k_max + 1):
        n = k * (k - 1) + 3
        if not is_prime(n, trial_primes):
            continue
        trace = k - 1
        checked = 0
        for prime in candidate_primes(n, args.min_prime, args.bound, trial_primes):
            checked += 1
            exponent = valuation(n, trace, prime)
            if exponent == 0:
                continue
            print(f"k={k} n={n} q={prime} v={exponent}", flush=True)
            if exponent % 2:
                break
        else:
            print(f"k={k} n={n} no certificate ({checked} primes)", flush=True)


if __name__ == "__main__":
    main()
