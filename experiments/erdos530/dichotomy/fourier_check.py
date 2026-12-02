"""Check the lattice identity P_k(a) = m * sum_{xi in Lambda(a)} prod c(xi_i)
for k = 3, 4 against exact piecewise-linear quadrature of
P_k = m * int_0^1 [h - span(0, <d_1 t>, ..., <d_{k-1} t>)]_+ dt.
Stdlib only.  Usage: python3 fourier_check.py"""
import cmath, math
from fractions import Fraction as F
from itertools import product

def centered(x):
    return (x + F(1, 2)) % 1 - F(1, 2)

def exact(points, m):
    """Exact P_k for an integer k-set (all retained in one fibre)."""
    a0 = points[0]
    ds = [abs(a - a0) for a in points[1:]]
    h = F(1, 2 * m)
    diffs = {abs(x - y) for x in points for y in points if x != y}
    cuts = {F(0), F(1)}
    for d in diffs:
        for s in (0, h, 1 - h, F(1, 2)):
            cuts.update((k + s) / F(d) for k in range(d))
    cuts = sorted(cuts)
    tot = F(0)
    for l, r in zip(cuts, cuts[1:]):
        t = (l + r) / 2
        res = [F(0)] + [centered((a - a0) * t) for a in points[1:]]
        tot += (r - l) * max(F(0), h - (max(res) - min(res)))
    return m * tot

def c(xi, h):
    if xi == 0:
        return h
    return (1 - cmath.exp(-2j * math.pi * xi * h)) / (2j * math.pi * xi)

def lattice3(points, m, J=200000):
    a0, a1, a2 = points
    p, q = a1 - a0, a2 - a0
    g = math.gcd(p, q); p //= g; q //= g
    h = 1 / (2 * m)
    s = h ** 3
    for j in range(1, J):
        for jj in (j, -j):
            s += c((p - q) * jj, h) * c(q * jj, h) * c(-p * jj, h)
    return m * s

def lattice4(points, m, B=400):
    a = points
    h = 1 / (2 * m)
    s = 0
    for x1 in range(-B, B + 1):
        for x2 in range(-B, B + 1):
            # solve x3 from sum xi_i (a_i - a_0) = 0
            num = -(x1 * (a[1] - a[0]) + x2 * (a[2] - a[0]))
            d3 = a[3] - a[0]
            if num % d3:
                continue
            x3 = num // d3
            x0 = -(x1 + x2 + x3)
            s += c(x0, h) * c(x1, h) * c(x2, h) * c(x3, h)
    return m * s

if __name__ == "__main__":
    worst = 0
    for pts in ((0, 1, 2), (0, 1, 3), (0, 2, 5), (0, 3, 7), (0, 9, 17), (0, 5, 13)):
        for m in (1, 2, 3, 5):
            e = float(exact(list(pts), m)); f = lattice3(pts, m)
            worst = max(worst, abs(e - f)); assert abs(f.imag) < 1e-9
            print("k=3", pts, m, e, round(f.real, 10))
    assert worst < 1e-8, worst
    w4 = 0
    for pts in ((0, 1, 2, 3), (0, 1, 3, 7), (0, 2, 3, 7), (0, 1, 4, 6)):
        for m in (1, 2, 3):
            e = float(exact(list(pts), m)); f = lattice4(pts, m)
            w4 = max(w4, abs(e - f) / e); assert abs(f.imag) < 1e-9
            print("k=4", pts, m, e, round(f.real, 8), "generic", 1 / (16 * m ** 3))
    assert w4 < 1e-2, w4
    print("lattice identity agrees: k=3 max abs err %.1e, k=4 max rel err %.1e (truncated sums)" % (worst, w4))
