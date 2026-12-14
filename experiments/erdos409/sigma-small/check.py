"""Stdlib check for ErdosSwarm/Erdos409SigmaSmall.lean.

Usage: python3 -I experiments/erdos409/sigma-small/check.py ErdosSwarm/Erdos409SigmaSmall.lean

Reads N and the fuel from `all_reach`, then checks with separate code (σ from the prime
factorisation, primality by trial division up to √v) that every 2 ≤ n ≤ N reaches a prime
under v ↦ σ(v) − 1 within fuel terms, and reports the longest orbit.
"""
import re
import sys


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def sigma(n):
    s = 1
    for p, e in factor(n).items():
        s *= (p ** (e + 1) - 1) // (p - 1)
    return s


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    src = open(sys.argv[1], encoding="utf-8").read()
    m = re.search(r"theorem all_reach : \(List\.range' 2 (\d+)\)\.all \(reaches (\d+)\) = true", src)
    assert m, "all_reach not found"
    count, fuel = int(m.group(1)), int(m.group(2))
    N = count + 1
    for name in ("sigma_termination_le_%d" % N, "sigma_prime_termination_le_%d" % N):
        assert re.search(r"theorem %s\b" % name, src), name
    for bad in ("sorry", "admit", "native_decide"):
        assert not re.search(r"\b%s\b" % bad, re.sub(r"/-.*?-/", "", src, flags=re.S)), bad
    worst, top = (0, 0), (0, 0)
    for n in range(2, N + 1):
        v, i = n, 0
        while not is_prime(v):
            v = sigma(v) - 1
            i += 1
            assert i < fuel, (n, i)
        worst = max(worst, (i, n))
        top = max(top, (v, n))
    # cross-check sigma against the divisor-sum definition on small values
    for n in range(1, 3000):
        assert sigma(n) == sum(d for d in range(1, n + 1) if n % d == 0), n
    print("N = %d, fuel = %d" % (N, fuel))
    print("longest orbit: n = %d, %d steps" % (worst[1], worst[0]))
    print("largest prime reached: %d (from n = %d)" % top)
    print("ALL PASS")


if __name__ == "__main__":
    main()
