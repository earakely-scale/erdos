#!/usr/bin/env python3
"""Red-team attack A4: explicit large Sidon subsets of random q-hosts at large M.

Exact maxima (redteam_sidon.py) stop near M = 300.  Here the adversary uses
structure instead: a Bose set B mod m = p^2 - 1 (|B| = p, Sidon mod m) and all
its affine images lam*B + t mod m (gcd(lam, m) = 1), each a Sidon subset of
[1, m] after adding 1.  For a Bernoulli-q host R in [1, m] it maximises
|(lam*B + t) cap R| over every t (cyclic correlation by FFT) and over the first
`lams` units lam.  Each reported witness is rebuilt and checked to be a Sidon
subset of R in exact integer arithmetic.

The claim of NOTES.md says that whp max Sidon(R) <= (sqrt(d(q)) + o(1)) sqrt(m),
i.e. ratio F / sqrt(q m) <= sqrt((2 + q^3)/3) + o(1).  A single image gives
about q*p, ratio about sqrt(q) < sqrt((2+q^3)/3); the maximum over about m^2
images adds a fluctuation of order sqrt(p log m), which is o(sqrt m) but large
at computable m.  The output shows how fast that excess decays.
Run: python3 -B redteam_bose.py q_num q_den seed lams p [p ...]
"""
import math
import random
import sys
from fractions import Fraction as Fr

import numpy as np


def factor(n):
    out, d = set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def bose(p):
    """Bose Sidon set mod p^2 - 1 via GF(p^2) = GF(p)[x]/(x^2 - r)."""
    r = next(a for a in range(2, p) if pow(a, (p - 1) // 2, p) == p - 1)
    m = p * p - 1

    def mul(u, v):
        return ((u[0] * v[0] + r * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)

    def power(u, e):
        res, base = (1, 0), u
        while e:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    primes = factor(m)
    theta = next((a, b) for a in range(p) for b in range(1, p)
                 if all(power((a, b), m // l) != (1, 0) for l in primes))
    B, cur = [], (1, 0)
    for a in range(m):
        if cur[1] == theta[1]:
            B.append(a)
        cur = mul(cur, theta)
    assert len(B) == p
    sums = {}
    for i, a in enumerate(B):
        for b in B[i:]:
            s = (a + b) % m
            assert s not in sums, "Bose set is not Sidon mod m"
            sums[s] = 1
    return m, B


def is_sidon(S):
    seen = set()
    S = sorted(S)
    for i, a in enumerate(S):
        for b in S[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    if len(sys.argv) < 6:
        sys.exit(__doc__)
    if int(sys.argv[2]) <= 0:
        sys.exit("q_den must be positive")
    q = Fr(int(sys.argv[1]), int(sys.argv[2]))
    seed, lams = int(sys.argv[3]), int(sys.argv[4])
    if not 0 < q <= 1 or lams < 1:
        sys.exit("need 0 < q <= 1 and lams >= 1")
    for p in map(int, sys.argv[5:]):
        if p < 3 or any(p % k == 0 for k in range(2, math.isqrt(p) + 1)):
            sys.exit(f"p = {p} must be an odd prime")
    claim = math.sqrt((2 + float(q) ** 3) / 3)
    print(f"q={q}: claimed limit sqrt((2+q^3)/3)={claim:.4f}, single-image heuristic sqrt(q)={math.sqrt(q):.4f}")
    for p in map(int, sys.argv[5:]):
        m, B = bose(p)
        rng = random.Random(seed * 1000003 + p)
        R = np.array([1 if rng.random() < q else 0 for _ in range(m)], dtype=float)
        fR = np.fft.rfft(R)
        units = [lam for lam in range(1, m) if math.gcd(lam, m) == 1][:lams]
        best = (-1, None, None)
        for lam in units:
            ind = np.zeros(m)
            ind[[(lam * b) % m for b in B]] = 1.0
            corr = np.fft.irfft(fR * np.conj(np.fft.rfft(ind)), n=m)
            t = int(np.argmax(corr))
            c = int(round(corr[t]))
            if c > best[0]:
                best = (c, lam, t)
        c, lam, t = best
        S = sorted({(lam * b + t) % m + 1 for b in B if R[(lam * b + t) % m] == 1})
        assert len(S) == c and is_sidon(S), "witness check failed"
        n = int(R.sum())
        print(f"p={p} m={m} |R|={n} images={len(units)}*{m} best={c} (lam={lam}, t={t}) "
              f"F/sqrt(qm)>={c / math.sqrt(float(q) * m):.4f} F/sqrt|R|>={c / math.sqrt(n):.4f} "
              f"excess over q*p in sqrt(qm) units={(c - float(q) * p) / math.sqrt(float(q) * m):.4f}",
              flush=True)


if __name__ == "__main__":
    main()
