"""Greedy certificate primes for Brocard's equation n! + 1 = m^2 (Erdős #398), n <= N.

For a prime q > max(2, N), n! + 1 is a quadratic non-residue mod q when
(n! mod q + 1)^((q-1)/2) % q == q - 1 (Euler's criterion).  Walk through the primes above N and
keep each one that certifies a still-uncovered n, until every n <= N other than 4, 5, 7 is
covered.  Prints the primes as the Lean list `qs` of ErdosSwarm/Erdos398Small.lean.

Usage: python3 -I gen.py 2000
"""
import sys


def is_prime(q):
    if q < 2:
        return False
    d = 2
    while d * d <= q:
        if q % d == 0:
            return False
        d += 1
    return True


def main():
    N = int(sys.argv[1])
    rem = [n for n in range(N + 1) if n not in (4, 5, 7)]
    qs = []
    q = N
    while rem:
        q += 1
        if not is_prime(q):
            continue
        f, fm = 1, []
        for n in range(N + 1):
            if n > 0:
                f = f * n % q
            fm.append(f)
        new = [n for n in rem if pow(fm[n] + 1, (q - 1) // 2, q) != q - 1]
        if len(new) < len(rem):
            qs.append(q)
        rem = new
    # sanity: the three solutions really are squares, and every other n <= N is certified
    from math import factorial, isqrt
    for n in (4, 5, 7):
        assert isqrt(factorial(n) + 1) ** 2 == factorial(n) + 1
    for n in range(N + 1):
        if n in (4, 5, 7):
            continue
        assert any(pow(factorial(n) % p + 1, (p - 1) // 2, p) == p - 1 for p in qs), n
    print(len(qs), qs)


if __name__ == "__main__":
    main()
