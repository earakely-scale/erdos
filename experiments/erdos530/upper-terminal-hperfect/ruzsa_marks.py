"""Stage 1: how many of the eight marks fit in one affine image of a Ruzsa Sidon set.

Ruzsa: R_p = {x mod p(p-1) : x = i mod (p-1), x = g^i mod p}. Its affine images are exactly
  A(h, lam, d) = {x mod n : x mod p == lam * h^(x mod (p-1)) + d}, h primitive, lam != 0.
Mark y lies in A iff the point (h^y, y) of F_p^2 lies on the line Y = lam*X + d.
So the max number of marks in one image is the max number of collinear points (h^{y_i}, y_i mod p) over primitive h.
Run: python3 -B ruzsa_marks.py <row.json> <nprimes>
"""
import json
import sys
from itertools import combinations
from math import gcd, isqrt

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def is_prime(n):
    return n >= 2 and all(n % q for q in range(2, isqrt(n) + 1))


def factor(n):
    f, q = [], 2
    while q * q <= n:
        if n % q == 0:
            f.append(q)
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        f.append(n)
    return f


def primitive_root(p):
    fs = factor(p - 1)
    g = 2
    while any(pow(g, (p - 1) // q, p) == 1 for q in fs):
        g += 1
    return g


def power_table(g, p):
    G = np.empty(p - 1, dtype=np.int64)
    x = 1
    for e in range(p - 1):
        G[e] = x
        x = x * g % p
    return G


def max_collinear(p, marks):
    """Max over primitive h of the largest number of marks collinear as (h^y, y) in F_p^2; returns (best, witness)."""
    g = primitive_root(p)
    G = power_table(g, p)
    a = np.arange(1, p - 1, dtype=np.int64)
    a = a[np.gcd(a, p - 1) == 1]
    ym = [y % (p - 1) for y in marks]
    yp = [y % p for y in marks]
    H = [G[(a * e) % (p - 1)] for e in ym]  # h^y for every primitive h = g^a
    best = np.full(len(a), 2, dtype=np.int64)
    for i, j in combinations(range(len(marks)), 2):
        dy = (yp[j] - yp[i]) % p
        dH = (H[j] - H[i]) % p
        cnt = np.full(len(a), 2, dtype=np.int64)
        for k in range(len(marks)):
            if k in (i, j):
                continue
            # collinear: (H_k - H_i) * dy == (y_k - y_i) * dH  (mod p)
            lhs = ((H[k] - H[i]) % p) * dy % p
            rhs = ((yp[k] - yp[i]) % p) * dH % p
            cnt += (lhs == rhs)
        best = np.maximum(best, cnt)
    top = int(best.max())
    w = int(a[int(best.argmax())])
    return top, g, w, int((best >= 3).sum()), int((best >= 4).sum()), len(a)


def main():
    row = json.load(open(sys.argv[1]))
    nprimes = int(sys.argv[2])
    ell = row["ell"]
    m = ell**4
    marks = row["I"]
    need = -(-4 * m // 5)
    p = m
    done = 0
    while done < nprimes and p - 1 >= need:
        if is_prime(p):
            top, g, a, n3, n4, nh = max_collinear(p, marks)
            print(f"p={p} n=p(p-1)={p*(p-1)} |R|={p-1} (>= {need}) g={g} primitive h: {nh}; "
                  f"h with >=3 marks: {n3}, >=4: {n4}; max marks in one image: {top} (h=g^{a})", flush=True)
            done += 1
        p -= 1


if __name__ == "__main__":
    main()
