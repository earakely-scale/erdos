#!/usr/bin/env python3
"""Erdős #389: least k >= 1 with n(n+1)...(n+k-1) | (n+k)(n+k+1)...(n+2k-1), for n = 1..N.

Usage: python3 -I mink.py [N] [KMAX]   (defaults N = 11, KMAX = 50000; about 10 s)

The product condition is (n+k-1)!^2 | (n-1)! (n+2k-1)!, checked prime by prime with
Legendre's formula. For n <= 7 the script also recomputes the least k by exact integer
division of the two products, as an independent check of the valuation test.
"""
import sys

EXPECTED = {1: 1, 2: 5, 3: 4, 4: 207, 5: 206, 6: 2475, 7: 984, 8: 8171, 9: 8170,
            10: 45144, 11: 45143}


def primes_upto(m):
    s = bytearray([1]) * (m + 1)
    s[0] = s[1] = 0
    for i in range(2, int(m ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(m + 1) if s[i]]


def vfact(m, p):
    """v_p(m!) by Legendre's formula."""
    r = 0
    while m:
        m //= p
        r += m
    return r


def good_valuation(n, k, primes):
    for p in primes:
        if p > n + k - 1:
            return True
        if 2 * vfact(n + k - 1, p) > vfact(n - 1, p) + vfact(n + 2 * k - 1, p):
            return False
    return True


def least_valuation(n, kmax, primes):
    for k in range(1, kmax + 1):
        if good_valuation(n, k, primes):
            return k
    return None


def least_exact(n, kmax):
    a, b = n, n + 1  # k = 1: A = n, B = n + 1
    for k in range(1, kmax + 1):
        if b % a == 0:
            return k
        # step to k + 1: A *= n + k ; B = B (n + 2k)(n + 2k + 1) / (n + k)
        a *= n + k
        num = b * (n + 2 * k) * (n + 2 * k + 1)
        assert num % (n + k) == 0
        b = num // (n + k)
    return None


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 50000
    primes = primes_upto(N + 2 * KMAX + 1)
    for n in range(1, N + 1):
        k = least_valuation(n, KMAX, primes)
        line = f"n = {n}: least k = {k}"
        if n <= 7:
            ke = least_exact(n, KMAX)
            assert ke == k, (n, k, ke)
            line += " (exact division agrees)"
        print(line, flush=True)
        if n in EXPECTED:
            assert k == EXPECTED[n], (n, k, EXPECTED[n])
    print("OK")


if __name__ == "__main__":
    main()
