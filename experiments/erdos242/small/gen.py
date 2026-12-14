"""Erdős–Straus witnesses for Mordell's six classes mod 840.

usage: python3 gen.py Q out.json
For q < Q and r in [1, 121, 169, 289, 361, 529] (in that order), n = 840 q + r, writes one
triple (x, y, z) with 1 <= x < y < z and 4 x y z = n (y z + x z + x y); n = 1 gets (0, 0, 0).
x is the smallest value >= n // 4 + 1 that has a split, and among the splits of
4/n - 1/x = a/b (lowest terms) the one with the smallest z is kept: (a y - b)(a z - b) = b^2,
so y = (b + d) / a and z = (b + b^2 / d) / a for a divisor d < b of b^2.
"""
import json
import sys
from math import gcd

R = [1, 121, 169, 289, 361, 529]


def factor(m):
    f = {}
    d = 2
    while d * d <= m:
        while m % d == 0:
            f[d] = f.get(d, 0) + 1
            m //= d
        d += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


def divisors(f):
    ds = [1]
    for p, e in f.items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return ds


def witness(n):
    x = n // 4 + 1
    while True:
        a, b = 4 * x - n, n * x
        g = gcd(a, b)
        a //= g
        b //= g
        best = None
        for d in divisors({p: 2 * e for p, e in factor(b).items()}):
            if d < b and (b + d) % a == 0 and (b + b * b // d) % a == 0:
                y, z = (b + d) // a, (b + b * b // d) // a
                if x < y < z and (best is None or z < best[2]):
                    best = (x, y, z)
        if best:
            return best
        x += 1


def main():
    Q = int(sys.argv[1])
    rows = []
    for q in range(Q):
        row = []
        for r in R:
            n = 840 * q + r
            if n <= 2:
                row.append((0, 0, 0))
                continue
            x, y, z = witness(n)
            assert 1 <= x < y < z and 4 * x * y * z == n * (y * z + x * z + x * y)
            row.append((x, y, z))
        rows.append(row)
    with open(sys.argv[2], "w") as fh:
        json.dump(rows, fh)
    print(len(rows), "rows; max z =", max(t[2] for r in rows for t in r))


if __name__ == "__main__":
    main()
