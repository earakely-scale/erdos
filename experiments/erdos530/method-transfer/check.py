#!/usr/bin/env python3
"""Back-of-envelope constants for experiments/erdos530/method-transfer/NOTES.md.

Standard library only. Exact rational arithmetic where the claim is an identity,
floats (printed to 6 decimals) where it is a numerical estimate.
Run: python3 check.py   (well under a second)
"""
from fractions import Fraction as Fr
from math import exp, factorial, sqrt

ok = True
def claim(cond, msg):
    global ok
    print(("PASS " if cond else "FAIL ") + msg)
    ok &= bool(cond)

# 1. Random-host floor F_h(q) = max_L (1-(1-q)^L)/(Lq)^{1/h}  (upper-hosts Prop. 3 for h=2;
#    the same Singer/Bose-Chowla fibre argument for B_h templates of size ~ v^{1/h}).
def F(h, q, Lmax=200000):
    best, arg = 0.0, 0
    for L in range(1, Lmax):
        v = (1 - (1 - q) ** L) / (L * q) ** (1 / h)
        if v > best:
            best, arg = v, L
        elif L > 4 * arg + 10:
            break
    return best, arg

def F0(h):  # q -> 0 limit: sup_x (1-e^{-x}) / x^{1/h}, unimodal -> ternary search
    f = lambda x: (1 - exp(-x)) / x ** (1 / h)
    lo, hi = 1e-6, 50.0
    for _ in range(200):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(a) < f(b): lo = a
        else: hi = b
    return f(lo), lo

for h in (2, 3, 4, 5):
    claim(all(F(h, k / 1000)[0] > F0(h)[0] for k in range(1, 1000)),
          f"h={h}: F_h(q) > F_h(0) for q = k/1000, k = 1..999 (so F_h(0) is the floor)")
claim(abs(F(2, 0.5)[0] - 0.75) < 1e-12, "F_2(1/2) = 3/4 (matches upper-hosts table)")
claim(abs(F(2, 0.01)[0] - 0.639777) < 5e-7, "F_2(1/100) = 0.639777 (matches upper-hosts table)")
for h in (2, 3, 4, 5):
    v, x = F0(h)
    print(f"     F_{h}(0) = {v:.6f} at x = Lq = {x:.4f};  F_{h}(1/1000) = {F(h, 0.001)[0]:.6f}")

# 2. Lower constants c_h from experiments/erdos530/bh/NOTES.md.
def c(h):
    return (2 * h * (h - 1) / (2 * h - 1)) ** ((h - 1) / h) / (2 * h - 1)
claim(abs(c(2) - 2 / (3 * sqrt(3))) < 1e-15, "c_2 = 2/(3*sqrt 3)")
for h in (3, 4, 5):
    print(f"     c_{h} = {c(h):.9f}")

# 3. Interval upper constant for B_3 (Erdos #241): Green (7/2)^{1/3}, Green-White (2/mu)^{1/3}.
green = 3.5 ** (1 / 3)
white = (2 / 0.574636066) ** (1 / 3)
print(f"     #241 upper: Green {green:.6f}, Green-White {white:.6f}  (so l_3(N) <= {white:.4f} N^(1/3))")
claim(F0(3)[0] < white, "F_3(0) < Green-White constant: a thinned interval could in principle beat the interval bound")

# 4. The h-th moment of the threshold inequality (4) of upper-push/NOTES.md:
#    p^h = int_0^p h(h-1) u^{h-2} (p-u) du, so sum w p^h <= [h(h-1) int_0^1 t^{h-2}(1-t)^2 dt] q^{h-1} alpha_w
#    in the q -> 0 limit.  The bracket is 2/(h+1); for h = 2 it is lim d(q)/q = 2/3.
def poly_int01(coeffs):  # coeffs[i] = coefficient of t^i
    return sum(Fr(a) / (i + 1) for i, a in enumerate(coeffs))
def bracket(h):
    # t^{h-2} (1 - 2t + t^2)
    co = [0] * (h + 1)
    co[h - 2] += 1; co[h - 1] += -2; co[h] += 1
    return h * (h - 1) * poly_int01(co)
for h in range(2, 9):
    claim(bracket(h) == Fr(2, h + 1), f"h={h}: h(h-1) int_0^1 t^(h-2)(1-t)^2 dt = 2/{h+1}")
dq = lambda q: q * (2 + q ** 3) / 3
claim(all(abs(Fr(dq(Fr(1, n))) / Fr(1, n) - Fr(2, 3)) <= Fr(1, n ** 3) for n in (10, 100, 1000)),
      "d(q)/q = (2+q^3)/3 -> 2/3")

# 5. A naive B_h transfer (h-th marginals + h-fold sum count) would give
#    E alpha <= C_h q^{(h-2)/h} N^{1/h} with C_h = (2/(h+1) * h * h!)^{1/h} independent of q.
#    For h >= 3 this drops below the random-host floor F_h(q) for small q: contradiction,
#    so that chain of inequalities is false for h >= 3 (cross terms are not controlled).
for h in (3, 4):
    Ch = (2 / (h + 1) * h * factorial(h)) ** (1 / h)
    q = 0.5
    while Ch * q ** ((h - 2) / h) >= F(h, q)[0]:
        q /= 2
    print(f"     h={h}: C_h = {Ch:.4f}; naive bound {Ch * q ** ((h - 2) / h):.4f} < floor F_h(q) = {F(h, q)[0]:.4f} at q = 2^-{round(-__import__('math').log2(q))}")
    claim(Ch * q ** ((h - 2) / h) < F(h, q)[0], f"h={h}: naive transfer contradicts the fibre floor")

# 6. Erdos #772: sparse random hosts with bounded representation function.
#    p = M^-a.  Sums with >= r unordered representations: about M (M p^2)^r = M^{1+r(1-2a)};
#    deleting one point per such sum is o(N) = o(M^{1-a}) iff a > r/(2r-1).
#    KLRS plateau (M^-2/3 << p << M^-1/3): largest Sidon subset M^{1/3+o(1)}.
#    With N = M^{1-a}, the Sidon exponent in N tends to (1/3)/(1 - r/(2r-1)) = (2r-1)/(3(r-1)).
for k in (4, 6, 8, 10, 20, 100):
    r = (k + 2) // 2          # fewest distinct unordered pairs a<b giving > k ordered representations (2r > k)
    # A doubled pair a+a with r-1 distinct pairs gives 2r-1 ordered ones (> k only for even k); it costs about
    # M p (M p^2)^(r-1) deletions, which is o(pM) as soon as a > 1/2; since 1/2 < r/(2r-1), it never binds.
    a = Fr(r, 2 * r - 1)
    claim(Fr(1, 3) < a < Fr(2, 3), f"k={k}: r={r}, a*={a} lies in the KLRS plateau (1/3, 2/3)")
    e = Fr(1, 3) / (1 - a)
    print(f"     k={k}: random admissible host gives H_k(n) <= n^({e} + o(1)) = n^{float(e):.4f}; Erdos has n^(2/3)")
claim(all(Fr(1, 3) / (1 - Fr(r, 2 * r - 1)) > Fr(2, 3) for r in range(2, 1000)),
      "every fixed k: random admissible hosts are worse than Erdos's n^(2/3)")

print("ALL PASS" if ok else "SOME FAIL")
raise SystemExit(0 if ok else 1)
