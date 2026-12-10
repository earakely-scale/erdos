#!/usr/bin/env python3
"""Exact checker for configurations of the counting relaxations of the terminal step.

A configuration is a pair of step functions on [0,1] with n equal cells of width h=1/n,
  f = F/den >= 0  (seed density: the seed has m f(y) dy points in [yM, (y+dy)M]),
  g = G/den >= 0  (outsider density, same units),
and a capacity cap in {1, 2}.  The relaxation asks, for every distance u in (0,1),
  (i)   A(u) = int f(y) f(y+u) dy <= 1,
  (ii)  C(u) = int g(y) (f(y+u) + f(y-u)) dy <= cap * (1 - A(u)),
  (iii) int_I f <= sqrt|I| for every interval I in [0,1].
cap = 2 is (R): outsider distances avoid seed differences and each is used at most twice.
cap = 1 is (R'): each free distance is used at most once.
On a common grid A and C are piecewise linear in u with knots at multiples of h, so
(i)-(ii) hold for all u in (0,1) iff they hold at u = 0+ and at u = kh, 1 <= k < n
(at u = 0+, A = h sum f_i^2 and C = 2h sum g_i f_i).  For (iii), on each pair of cells
containing the endpoints, int_I f is linear in each endpoint and sqrt|I| is concave,
so the difference is convex and peaks at cell boundaries; cell-aligned intervals suffice.
All checks use Python integers.  Prints x = int f and t = int g as exact fractions, whether
x >= 43/50 and t > 1, and min(1,t)/(1-x) (NOTES.md, Lemma 1.1) as an exact fraction and as a
decimal rounded down.
"""
import json, sys
from fractions import Fraction as Fr


def check(cfg):
    n, den, cap = cfg["n"], cfg["den"], cfg["cap"]
    F, G = cfg["F"], cfg["G"]
    assert len(F) == n and len(G) == n and min(F) >= 0 and min(G) >= 0 and cap in (1, 2)
    nD2 = n * den * den                      # 1 in units of h/den^2
    for k in range(n):
        if k == 0:
            SA = sum(v * v for v in F)
            SC = 2 * sum(G[i] * F[i] for i in range(n))
        else:
            SA = sum(F[i] * F[i + k] for i in range(n - k))
            SC = sum(G[i] * F[i + k] + F[i] * G[i + k] for i in range(n - k))
        assert SA <= nD2, ("(i) fails at k", k)
        assert SC <= cap * (nD2 - SA), ("(ii) fails at k", k)
    pre = [0]
    for v in F:
        pre.append(pre[-1] + v)
    for i in range(n):
        for j in range(i + 1, n + 1):
            s = pre[j] - pre[i]              # int_I f = s/(n den), |I| = (j-i)/n
            assert s * s <= (j - i) * n * den * den, ("(iii) fails", i, j)
    x = Fr(sum(F), n * den)
    t = Fr(sum(G), n * den)
    return x, t


if __name__ == "__main__":
    for path in sys.argv[1:]:
        cfg = json.load(open(path))
        x, t = check(cfg)
        floor = min(Fr(1), t) / (1 - x)
        down = Fr((floor * 10**4).__floor__(), 10**4)   # decimal rounded down
        assert down <= floor
        print(f"{path}: cap={cfg['cap']} x={x} t={t}  (x>=43/50: {x >= Fr(43, 50)}, t>1: {t > 1})\n"
              f"  min(1,t)/(1-x) = {floor} >= {float(down):.4f} (rounded down)")
