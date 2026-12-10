#!/usr/bin/env python3
"""Exact branch-and-bound for the ceiling of lifted terminal pairs (NOTES.md, Section 4).

For a lift with p = floor(M/v) bounded, theta = (M - p v)/v, lambda = |Sigma|/sqrt(v) and
mu = |Sigma cap J|/sqrt(v), the limit pair obeys (Lemma 4.2; u <= 1 when p = 0)
    x <= X = lambda/r,   u <= (p lambda + mu)/r, so u - X <= T = ((p-1) lambda + mu)/r,
    r = sqrt(p + theta) >= 1 for p >= 1, 0 <= lambda <= 1,
    mu <= min(lambda, theta lambda + sqrt((1-lambda^2) theta (1-theta))).
By Lemma 4.3, for x < 1: if u <= 1 then min(1,t)/(1-x) <= 1; if u > 1 then p >= 1,
X < 1 and, by monotonicity in x and u,
    min(1,t)/(1-x) <= min(1, T)/(1 - X).
This script proves  min(1,T)/(1-X) <= BOUND  for every p >= 1 and all (theta, lambda) in
[0,1]^2, with Python Fractions and outward-rounded square roots:
  * p >= 3: X <= 1/sqrt(3), so the ratio is at most 1/(1 - 1/sqrt 3) < BOUND.
  * p = 1, theta <= 1/100: closed-form estimate (checked below with exact arithmetic).
  * p = 1, theta >= 1/100 and p = 2: boxes in (theta, lambda) are split until the
    box bound is at most BOUND.
"""
from fractions import Fraction as Fr
from math import isqrt

BOUND = Fr(53, 20)          # 2.65
SC = 10**15


def sqrt_up(q):
    q = Fr(q)
    assert q >= 0
    n = -(-q.numerator * SC * SC // q.denominator)    # ceil(q * SC^2)
    s = isqrt(n)
    if s * s < n:
        s += 1
    return Fr(s, SC)


def sqrt_dn(q):
    q = Fr(q)
    assert q >= 0
    return Fr(isqrt(q.numerator * SC * SC // q.denominator), SC)


def box_bound(p, t0, t1, l0, l1):
    """Upper bound of min(1,T)/(1-X) over theta in [t0,t1], lambda in [l0,l1]."""
    r = sqrt_dn(p + t0)
    X = l1 / r
    if X >= 1:
        return None
    half = Fr(1, 2)
    if t0 <= half <= t1:
        qmax = Fr(1, 4)
    else:
        tn = t1 if t1 < half else t0
        qmax = tn * (1 - tn)
    mu = min(l1, t1 * l1 + sqrt_up((1 - l0 * l0) * qmax))
    T = ((p - 1) * l1 + mu) / r
    return min(Fr(1), T) / (1 - X)


def prove(p, t_lo):
    stack = [(Fr(t_lo), Fr(1), Fr(0), Fr(1))]
    boxes = 0
    worst = Fr(0)
    while stack:
        t0, t1, l0, l1 = stack.pop()
        b = box_bound(p, t0, t1, l0, l1)
        if b is not None and b <= BOUND:
            boxes += 1
            worst = max(worst, b)
            continue
        assert t1 - t0 > Fr(1, 2**30) and l1 - l0 > Fr(1, 2**30), ("stuck", p, t0, l0)
        tm, lm = (t0 + t1) / 2, (l0 + l1) / 2
        stack += [(t0, tm, l0, lm), (t0, tm, lm, l1), (tm, t1, l0, lm), (tm, t1, lm, l1)]
    return boxes, worst


if __name__ == "__main__":
    # p >= 3: X <= lambda/sqrt(p) <= 1/sqrt(3).
    assert 1 / (1 - 1 / sqrt_dn(3)) <= BOUND
    # p = 1, theta <= 1/100 (NOTES.md, proof of Theorem 3.1): with c = 1 + sqrt(1 + 1/100) and K = BOUND,
    # need K/c > 1 and 2 <= 4 K (K/c - 1).
    c = 1 + sqrt_up(Fr(101, 100))
    assert BOUND / c > 1 and 2 <= 4 * BOUND * (BOUND / c - 1)
    total = 0
    for p, t_lo in ((1, Fr(1, 100)), (2, Fr(0))):
        boxes, worst = prove(p, t_lo)
        total += boxes
        print(f"p={p}: theta in [{t_lo},1] covered by {boxes} boxes, largest box bound "
              f"{float(worst):.5f} <= {BOUND}")
    print(f"lift ceiling: every lifted terminal pair refutes no slope above {BOUND} "
          f"({total} boxes)")
