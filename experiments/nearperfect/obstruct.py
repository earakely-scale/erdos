"""Generalized self-conjugacy obstruction for near-perfect cyclic Sidon sets.

n = k(k-1)+3, missing pair +-d with g = gcd(d, n).  For every divisor
w > 1 of n put u = w / gcd(w, g).  Theorem 1 of NOTES.md: if a prime p is
self-conjugate modulo w (p^j = -1 mod w for some j) then
  u = 1:  v_p(k-3) is even,
  u > 1:  v_p(Psi_u(k-1)) is even,
where Psi_u is the minimal polynomial of 2cos(2pi/u).  For u > 1 a prime
p not dividing u can divide Psi_u(k-1) only if p = +-1 mod u, and p = 1
mod u is never self-conjugate mod u > 2, so only p = -1 mod u is tested.

Usage: python3 obstruct.py KMIN KMAX [BOUND]
Prints, for each k, every class g and the certificate (w, u, p, v) found,
or OPEN.  All arithmetic is exact (Python integers).
"""
import sys
from math import gcd

from sympy import divisors, factorint, isprime, totient
from sympy.ntheory import n_order

EXACT_LIMIT = 10**30


def self_conjugate(p, w):
    if gcd(p, w) != 1:
        return False
    o = n_order(p, w)
    return o % 2 == 0 and pow(p, o // 2, w) == w - 1


def mobius(m):
    f = factorint(m)
    if any(e > 1 for e in f.values()):
        return 0
    return -1 if len(f) % 2 else 1


def G_mod(e, t, mod):
    """G_e(t) = 1 + sum_{i=1}^{(e-1)/2} S_i(t) mod `mod`, e odd >= 1.
    G_e(X+1/X) X^{(e-1)/2} = 1+X+...+X^{e-1}."""
    h = (e - 1) // 2
    total = 1 % mod
    s_prev, s = 2 % mod, t % mod
    for _ in range(h):
        total = (total + s) % mod
        s_prev, s = s, (t * s - s_prev) % mod
    return total


def G_exact(e, t):
    total, s_prev, s = 1, 2, t
    for _ in range((e - 1) // 2):
        total += s
        s_prev, s = s, t * s - s_prev
    return total


def val(x, p):
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def vp_psi(u, t, p, L=12):
    """v_p(Psi_u(t)) via Psi_u = prod_{e | u} G_e^{mu(u/e)}, mod p^L.
    Returns None if precision is insufficient (some G_e = 0 mod p^L)."""
    mod = p**L
    total = 0
    for e in divisors(u):
        mu = mobius(u // e)
        if mu == 0 or e == 1:
            continue
        x = G_mod(e, t, mod)
        if x == 0:
            return None
        total += mu * val(x, p)
    return total


def psi_exact(u, t):
    """Exact integer Psi_u(t)."""
    num, den = 1, 1
    for e in divisors(u):
        mu = mobius(u // e)
        if mu == 0 or e == 1:
            continue
        x = G_exact(e, t)
        if mu == 1:
            num *= x
        else:
            den *= x
    assert num % den == 0
    return num // den


def certificates(k, g, bound):
    n = k * (k - 1) + 3
    t = k - 1
    for w in divisors(n)[1:]:
        u = w // gcd(w, g)
        if u == 1:
            for p, v in sorted(factorint(k - 3).items()):
                if v % 2 and self_conjugate(p, w):
                    return (w, u, p, v)
            continue
        # Size estimate of Psi_u(t): degree phi(u)/2, roots in (-2, 2).
        deg = totient(u) // 2
        if (t + 2) ** deg < EXACT_LIMIT:
            val_ = psi_exact(u, t)
            for p, v in sorted(factorint(val_).items()):
                if v % 2 and self_conjugate(p, w):
                    return (w, u, p, v)
            continue
        p = u - 1
        while p <= bound:
            if isprime(p) and self_conjugate(p, w):
                if G_mod(u, t, p) == 0:  # Psi_u | G_u, cheap filter
                    v = vp_psi(u, t, p)
                    if v is not None and v % 2:
                        return (w, u, p, v)
            p += u
    return None


def main():
    kmin, kmax = int(sys.argv[1]), int(sys.argv[2])
    bound = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
    for k in range(kmin, kmax + 1):
        n = k * (k - 1) + 3
        parts = []
        open_ = []
        for g in divisors(n)[:-1]:
            c = certificates(k, g, bound)
            if c is None:
                open_.append(g)
                parts.append(f"g={g}:OPEN")
            else:
                parts.append("g=%d:w=%d,u=%d,p=%d,v=%d" % ((g,) + c))
        status = "EXCLUDED" if not open_ else "open_g=" + ",".join(map(str, open_))
        print(f"k={k} n={n} {status} | " + " ".join(parts), flush=True)


if __name__ == "__main__":
    main()
