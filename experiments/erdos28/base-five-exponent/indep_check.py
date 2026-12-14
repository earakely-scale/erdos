#!/usr/bin/env python3
"""Independent rigorous enclosure of tau = digitLogExponent 5 {0,1,3} (Erdős #28).

Inputs: README.md in this folder, and nothing else.  The definitions used are
its sections "The two carry counts" (the maps T_0..T_4), "A series indexed by
the digits after the last reset" (the series H and S_m) and "A finite
certificate for the exponent" (the endpoint tail bounds P_w^-, P_w^+).  This
file does not read, import, exec or call check.py, and does not read check.log.

What is computed
----------------
1. T_r is rebuilt from the ordered digit-pair counts c_s of D = {0,1,3} via the
   README identity P_{k+1}(n + Qr + 5Ql) = A c_{r+5l} + B c_{r+5l-1}, and is
   compared with the README table.
2. Brute force over all pairs of k-digit words (k <= --brute-k, default 6):
   for every target n < 5^k, the column T_w(1,0) of the digit word of n equals
   (P_k(n), P_k(n + 5^k)).
3. For each m in --m (default 10 12), with E = {0,1,2} and weights summing to 1,
       5H = log 12 + sum_{j<m} 2/5^{j+1} sum_{w in E^j} log(P(theta_w)/12)
                   + [tail],
       5^{-m} sum_{w in E^m} log(P_w^-/12) <= [tail] <= 5^{-m} sum log(P_w^+/12),
   and tau = 5H / (5 log 5).  P(theta)/12 = (2+u)(3+4u)/6 with u = theta(1-theta)
   is an exact rational for every word (theta_w = a/(a+b) for T_w(1,0) = (a,b)).
   P_w^- is the smaller endpoint value of P over the interval between the
   fractions of T_w(1,0) and T_w(0,1); P_w^+ is 18 if that interval contains
   1/2, else the larger endpoint value (README "Tail enclosure").

Outward rounding
----------------
Every logarithm is taken of an exact rational x >= 1 (x in [1, 3/2], or
x = 12, 5).  The rational is converted with one correctly rounded decimal
division and then decimal's ln, which the Python documentation specifies as
correctly rounded (ROUND_HALF_EVEN), both at 50 significant digits.  Since
ln is 1-Lipschitz on [1, oo) and |ln x| < 3, the total error is below
10^-47.  Each value L is stored as the integer interval
[floor(L*10^40) - 1, ceil(L*10^40) + 1] in units of 10^-40, which therefore
contains 10^40 * ln x.  Weighted sums are then exact integer arithmetic
(weights 2*5^{m-1-j} over the common denominator 5^m), the final division
uses exact Fractions with the interval endpoints chosen outward, and the
8-decimal bounds are floor (lower) and ceil (upper).
"""
import argparse
import decimal
import math
import sys
import time
from fractions import Fraction
from itertools import product

D = (0, 1, 3)
BASE = 5
E = (0, 1, 2)           # target digits that do not reset the column
SCALE_DIGITS = 40       # integer log unit 10^-40
SCALE = 10 ** SCALE_DIGITS
CTX = decimal.Context(prec=50, rounding=decimal.ROUND_HALF_EVEN,
                      traps=[decimal.InvalidOperation, decimal.DivisionByZero,
                             decimal.Overflow])

# README table: T_r(A, B)
README_TABLE = {
    0: lambda A, B: (A, 2 * B),
    1: lambda A, B: (2 * A + B, A),
    2: lambda A, B: (A + 2 * B, B),
    3: lambda A, B: (2 * A + B, 0),
    4: lambda A, B: (2 * A + 2 * B, 0),
}


def pair_counts():
    """c_s = #{(d, e) in D^2 : d + e = s}."""
    c = {}
    for d, e in product(D, D):
        c[d + e] = c.get(d + e, 0) + 1
    return c


def build_maps():
    """T_r as 2x2 integer matrices ((c_r, c_{r-1}), (c_{r+5}, c_{r+4}))."""
    c = pair_counts()
    assert [c.get(s, 0) for s in range(7)] == [1, 2, 1, 2, 2, 0, 1]
    maps = {}
    for r in range(BASE):
        maps[r] = ((c.get(r, 0), c.get(r - 1, 0)),
                   (c.get(r + BASE, 0), c.get(r + BASE - 1, 0)))
    for r, f in README_TABLE.items():
        (p, q), (s, t) = maps[r]
        for A, B in product(range(4), range(4)):
            assert f(A, B) == (p * A + q * B, s * A + t * B), (r, A, B)
    return maps


def apply(M, v):
    (p, q), (s, t) = M
    return (p * v[0] + q * v[1], s * v[0] + t * v[1])


def brute_force(maps, kmax):
    """Compare T_w(1,0) with direct counts (P_k(n), P_k(n+5^k)) for k <= kmax."""
    targets = 0
    pairs = 0
    for k in range(kmax + 1):
        Q = BASE ** k
        F = [sum(d * BASE ** i for i, d in enumerate(ds))
             for ds in product(D, repeat=k)]
        cnt = [0] * (2 * Q)
        for x in F:
            for y in F:
                cnt[x + y] += 1
        pairs += len(F) ** 2
        for n in range(Q):
            v = (1, 0)
            m = n
            for _ in range(k):            # least significant digit first
                v = apply(maps[m % BASE], v)
                m //= BASE
            assert v == (cnt[n], cnt[n + Q]), (k, n, v)
            assert v[0] >= 1
            targets += 1
    return targets, pairs


def u_of(a, b):
    """u = theta(1-theta) for the column (a, b), as a reduced pair (N, T)."""
    N = a * b
    T = (a + b) ** 2
    g = math.gcd(N, T)
    return N // g, T // g


def x_of_u(N, T):
    """P(theta)/12 = (2+u)(3+4u)/6 = (2T+N)(3T+4N)/(6T^2), reduced."""
    num = (2 * T + N) * (3 * T + 4 * N)
    den = 6 * T * T
    g = math.gcd(num, den)
    return num // g, den // g


_log_cache = {}


def log_interval(num, den):
    """Integers (lo, hi) with lo <= 10^40 ln(num/den) <= hi."""
    key = (num, den)
    r = _log_cache.get(key)
    if r is None:
        assert num >= den > 0
        if num == den:
            r = (0, 0)
        else:
            L = CTX.ln(CTX.divide(decimal.Decimal(num), decimal.Decimal(den)))
            s = L.scaleb(SCALE_DIGITS, CTX)
            r = (int(s.to_integral_value(rounding=decimal.ROUND_FLOOR)) - 1,
                 int(s.to_integral_value(rounding=decimal.ROUND_CEILING)) + 1)
        _log_cache[key] = r
    return r


def u_log(Nu, Tu):
    return log_interval(*x_of_u(Nu, Tu))


def less(u1, u2):
    return u1[0] * u2[1] < u2[0] * u1[1]


QUARTER = (1, 4)


def tail_bounds(M):
    """(lo of log(P_w^-/12), hi of log(P_w^+/12)) for the matrix T_w."""
    (a, c), (b, d) = M                    # columns T_w(1,0) = (a,b), T_w(0,1) = (c,d)
    assert a + b > 0 and c + d > 0
    u1 = u_of(a, b)
    u2 = u_of(c, d)
    umin, umax = (u1, u2) if less(u1, u2) else (u2, u1)
    if (a - b) * (c - d) <= 0:           # fractions on both sides of 1/2
        umax = QUARTER
    return u_log(*umin)[0], u_log(*umax)[1]


def matmul(A, B):
    (p, q), (r, s) = A
    (e, f), (g, h) = B
    return ((p * e + q * g, p * f + q * h), (r * e + s * g, r * f + s * h))


def enclose(maps, ms):
    """Return {m: (Fraction lo, Fraction hi, info)} for tau."""
    mmax = max(ms)
    level = [((1, 0), (0, 1))]            # T_w for w in E^j, j = 0
    exact_lo = []                         # per level j: sum_w lo(log(P(theta_w)/12))
    exact_hi = []
    tails = {}
    for j in range(mmax + 1):
        if j in ms:
            tlo = thi = 0
            for M in level:
                lo, hi = tail_bounds(M)
                tlo += lo
                thi += hi
            tails[j] = (tlo, thi, len(level))
        if j < mmax:
            slo = shi = 0
            for M in level:
                (a, _), (b, _) = M
                lo, hi = u_log(*u_of(a, b))
                slo += lo
                shi += hi
            exact_lo.append(slo)
            exact_hi.append(shi)
            if j + 1 <= mmax:
                level = [matmul(maps[r], M) for M in level for r in E]
    l12 = log_interval(12, 1)
    l5 = log_interval(5, 1)
    # Sanity (not part of the rigour): every cached interval brackets math.log.
    for (num, den), (lo, hi) in _log_cache.items():
        f = math.log(num / den) * SCALE
        assert lo <= hi and lo - 1e-14 * SCALE <= f <= hi + 1e-14 * SCALE
    out = {}
    for m in ms:
        # weights 2/5^{j+1} on 3^j words (j < m) and 5^-m on 3^m tail words sum to 1
        assert sum(2 * 3 ** j * BASE ** (m - 1 - j) for j in range(m)) + 3 ** m \
            == BASE ** m
        tlo, thi, nt = tails[m]
        nlo = sum(2 * BASE ** (m - 1 - j) * exact_lo[j] for j in range(m)) + tlo
        nhi = sum(2 * BASE ** (m - 1 - j) * exact_hi[j] for j in range(m)) + thi
        H5_lo = Fraction(l12[0]) + Fraction(nlo, BASE ** m)    # units 10^-40
        H5_hi = Fraction(l12[1]) + Fraction(nhi, BASE ** m)
        lo = H5_lo / (5 * l5[1])
        hi = H5_hi / (5 * l5[0])
        assert 0 < lo < hi
        nshort = sum(3 ** j for j in range(m))
        out[m] = (lo, hi, nshort, nt)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--m", type=int, nargs="+", default=[10, 12],
                    help="tail depths (default: 10 12)")
    ap.add_argument("--brute-k", type=int, default=6,
                    help="largest word length for the brute-force check (default 6)")
    args = ap.parse_args()
    if any(m < 1 or m > 13 for m in args.m):
        ap.error("--m values must lie in 1..13")
    if not 0 <= args.brute_k <= 7:
        ap.error("--brute-k must lie in 0..7")
    ms = sorted(set(args.m))

    t0 = time.time()
    maps = build_maps()
    print("T_0..T_4 rebuilt from c_s of D = {0,1,3}: match the README table.")
    targets, pairs = brute_force(maps, args.brute_k)
    print(f"Brute force, word lengths 0..{args.brute_k}: {targets} targets, "
          f"{pairs} ordered pairs; every T_w(1,0) = (P_k(n), P_k(n+5^k)).")
    res = enclose(maps, ms)
    print(f"Distinct rationals sent to decimal ln (prec 50): {len(_log_cache)}; "
          f"integer log unit 10^-{SCALE_DIGITS}.")
    prev = None
    for m in ms:
        lo, hi, nshort, nt = res[m]
        flo = math.floor(lo * 10 ** 8)
        fhi = math.ceil(hi * 10 ** 8)
        print(f"m = {m}: {nshort} words before the tail, {nt} tail words.")
        print(f"  {float(lo):.12f} <= tau <= {float(hi):.12f}   "
              f"(width {float(hi - lo):.3e})")
        print(f"  outward to 8 decimals: {flo}/10^8 < tau < {fhi}/10^8")
        if prev is not None:
            assert prev[0] <= lo and hi <= prev[1], "enclosures not nested"
            print(f"  nested inside the m = {prev[2]} enclosure.")
        prev = (lo, hi, m)
    if 10 in res and 12 in res:
        lo10, hi10 = res[10][0], res[10][1]
        lo12, hi12 = res[12][0], res[12][1]
        assert math.floor(lo10 * 10 ** 8) == 32296038
        assert math.ceil(hi10 * 10 ** 8) == 32297033
        a, b = Fraction(32296038, 10 ** 8), Fraction(32297033, 10 ** 8)
        assert a < lo12 and hi12 < b and hi12 - lo12 < Fraction(2, 10 ** 6)
        print("README endpoints 32296038/10^8 and 32297033/10^8 reproduced at m = 10;")
        print("the m = 12 enclosure lies strictly inside them, width < 2e-6.")
    print(f"Runtime {time.time() - t0:.1f} s, Python {sys.version.split()[0]}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O)")
    main()
