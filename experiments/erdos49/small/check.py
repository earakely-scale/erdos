"""Stdlib check for ErdosSwarm/Erdos49Small.lean.

Usage: python3 -I experiments/erdos49/small/check.py ErdosSwarm/Erdos49Small.lean

Reads the bound B from `cert_ok` and the pile certificate `cert` from the Lean file, then, with
separate code (φ from the prime factorisation, primality by trial division up to √n):
1. re-checks every condition of `certOK B cert`: each pile (p, l) has p prime, p ≤ max a 2 for
   a ∈ l, l strictly increasing with φ non-increasing; the p's strictly increasing; every
   1 ≤ n ≤ B in some pile;
2. recomputes f(N) for every 2 ≤ N ≤ B as the longest strictly φ-increasing subsequence of
   φ(1), …, φ(N) (patience sorting) and compares it with π(N).
"""
import bisect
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


def phi(n):
    r = n
    for p in factor(n):
        r = r // p * (p - 1)
    return r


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
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    src = open(sys.argv[1], encoding="utf-8").read()
    for bad in ("sorry", "admit", "native_decide"):
        assert not re.search(r"\b%s\b" % bad, re.sub(r"/-.*?-/", "", src, flags=re.S)), bad
    m = re.search(r"theorem cert_ok : certOK (\d+) cert = true := by decide \+kernel", src)
    assert m, "cert_ok not found"
    B = int(m.group(1))
    assert re.search(r"N ≤ %d → Erdos49\.f N = Nat\.primeCounting N" % B, src)
    body = re.search(r"def cert : List \(ℕ × List ℕ\) := \[(.*?)\]\n", src, flags=re.S).group(1)
    cert = [(int(p), [int(x) for x in l.split(",")])
            for p, l in re.findall(r"\((\d+), \[([\d,]+)\]\)", body)]
    assert body.count("(") == len(cert)
    # 1. the certificate's conditions
    for p, l in cert:
        assert is_prime(p) and all(p <= max(a, 2) for a in l), p
        assert all(l[i] < l[i + 1] and phi(l[i + 1]) <= phi(l[i]) for i in range(len(l) - 1)), p
    reps = [p for p, _ in cert]
    assert all(reps[i] < reps[i + 1] for i in range(len(reps) - 1))
    covered = set(x for _, l in cert for x in l)
    assert all(n in covered for n in range(1, B + 1))
    # 2. f(N) = π(N) for 2 ≤ N ≤ B, by an independent LIS computation
    tails, pi = [], 0
    for n in range(1, B + 1):
        v = phi(n)
        i = bisect.bisect_left(tails, v)
        if i == len(tails):
            tails.append(v)
        else:
            tails[i] = v
        pi += is_prime(n)
        if n >= 2:
            assert len(tails) == pi, n
    # cross-check φ against the gcd definition on small values
    from math import gcd
    for n in range(1, 2000):
        assert phi(n) == sum(1 for a in range(n) if gcd(n, a) == 1), n
    print("B = %d, %d piles, longest pile %d" % (B, len(cert), max(len(l) for _, l in cert)))
    print("certificate conditions: ok; f(N) = pi(N) for 2 <= N <= %d (LIS)" % B)
    print("ALL PASS")


if __name__ == "__main__":
    main()
