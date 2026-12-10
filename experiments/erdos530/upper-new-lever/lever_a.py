"""Lever (a) for Erdos #530: how the deletion step uses the terminal region.

Deletion with retention q = 1 - delta and the graph moment lemma
E y^X <= A^(2a-n) B^(n-a)  (equality for matchings plus isolates)
kills a retained pair (x, t) at target density kappa iff kappa > q*(x + delta*t).
So the method's squared coefficient for a region given by x <= 1 - G(t) is
    c^2 = inf_delta kappa(delta)^2 / (1 - delta),
    kappa(delta) = inf{k : (1-delta) * sup{1 - G(t) + delta*t : 1 - G(t) >= k} < k}.

Part 1 (exact, Fractions): with the proven region of upper-slope-floor 2.1 the infimum is
1 - 1/s, i.e. no gain.  Part 2 (exploration, floats): the same program on hypothetical regions.
"""
from fractions import Fraction as Fr
import math

S = Fr(2880000, 391819)          # slope of upper-slope-floor 2.1
D0 = 1 / S                      # delta = 1/s
XI = Fr(1, 1024)

def T(x, b, xi=XI):              # counting test of upper-slope2 (2): T(x,b) <= 2 + xi^2
    return x * x + b * (2 * x - Fr(5, 2) * (1 + xi - x))

def part1(s, label):
    """Exact: if the region contains the corner (1,0), the point (1 - t0/s, t0) at t0 = 4/5,
    and the cap points (k1, t) for every t >= 1, then c^2 >= 1 - 1/s."""
    print(f"Part 1 (exact), {label}: s = {s} ({float(s):.6f})", flush=True)
    d0 = 1 / s
    t0 = Fr(4, 5)
    x0 = 1 - t0 / s
    k1 = Fr(842, 1000)               # T(k1, 1) < 2 + xi^2: the counting lemma at b = 1 allows x = k1
    assert T(k1, 1) < 2 + XI ** 2
    # T(k1, b) is increasing in b, so the counting test allows k1 on all of [4/5, 1];
    # the kernel inequality 2(1-x) >= b*beta, beta = 2721/10000, allows k1 at every b <= 4/5
    assert 4.5 * k1 - Fr(5, 2) * (1 + XI) > 0
    assert 2 * (1 - k1) >= t0 * Fr(2721, 10000)
    d3 = 1 - k1 * k1 / (1 - d0)      # delta > d3 and kappa > k1 force c^2 > 1 - 1/s
    dstar = (2 * t0 - 1 + t0 / s) / (3 * t0)   # f(delta) = (1-delta)(1+(delta-1/s)t0)^2 increases up to dstar
    assert d0 < d3 < dstar
    assert x0 >= 1 - d0              # kappa > x0 also forces c^2 > x0^2/(1-delta) >= 1 - 1/s
    print(f"  x0 = 1 - t0/s = {float(x0):.6f}; T(842/1000, 1) - 2 - xi^2 = {float(T(k1,1)-2-XI**2):.6f} < 0")
    print(f"  1/s = {float(d0):.6f} < delta_3 = {float(d3):.6f} < delta* = {float(dstar):.6f}"
          f"  (2 t0 (1 - 1/s) = {float(2*t0*(1-d0)):.4f} > 1)")
    print(f"  => inf c^2 = 1 - 1/s = {float(1-d0):.8f}, c = {math.sqrt(1-d0):.8f}", flush=True)

import numpy as np

def kappa_of(delta, xs, ts, kmin):
    """float: minimal kappa > kmin with (1-delta)*max{x + delta t : x >= kappa} < kappa."""
    q = 1 - delta
    vals = xs + delta * ts
    order = np.argsort(-xs)
    xs_s, run = xs[order], np.maximum.accumulate(vals[order])
    # kappa feasible iff q*max{vals: x >= kappa} < kappa; as kappa decreases the max grows
    lo, hi = kmin, 1.0
    for _ in range(50):
        k = (lo + hi) / 2
        idx = np.searchsorted(-xs_s, -k, side="right")   # points with x >= k
        h = run[idx - 1] if idx > 0 else -1.0
        if q * h < k: hi = k
        else: lo = k
    return hi

def best_c(G, kmin, deltas):
    kmin = max(kmin, 1 - G(1.0))   # every t >= 1 with x <= 1 - G(1) is allowed
    ts = np.linspace(0, 1, 4001)
    xs = np.array([1 - G(t) for t in ts])
    best = (9, None)
    for d in deltas:
        k = kappa_of(d, xs, ts, kmin)
        c2 = k * k / (1 - d)
        if c2 < best[0]: best = (c2, d)
    return best

def xc(b, xi=1 / 1024):   # counting root of x^2 + b(2x - 2.5(1+xi-x)) = 2 + xi^2
    B = 4.5 * b; C = -2.5 * b * (1 + xi) - 2 - xi * xi
    return (-B + math.sqrt(B * B - 4 * C)) / 2

def part2():
    print("Part 2 (exploration): the program on hypothetical regions", flush=True)
    s = float(S)
    deltas = np.linspace(0.05, 0.40, 3501)
    kmin = 0.0
    def G_proven(t):
        g = min(t, 0.8) / s
        return max(g, 1 - xc(t)) if t > 0.8 else g
    c2, d = best_c(G_proven, kmin, deltas)
    print(f"  proven region: c = {math.sqrt(c2):.6f} at delta = {d:.4f} (sqrt(1-1/s) = {math.sqrt(1-1/s):.6f})", flush=True)
    for t1 in (0.3, 0.45, 0.579, 0.7):
        for s_hi in (6.0, 5.0, 4.0, 3.0):
            def G(t, t1=t1, s_hi=s_hi):
                g = min(t, t1) / s + max(0.0, t - t1) / s_hi
                return max(g, 1 - xc(t)) if t > 0.8 else g
            c2, d = best_c(G, kmin, deltas)
            print(f"  slope {s:.3f} on [0,{t1}], slope {s_hi} on [{t1},1] (cap x <= {1-G(1.0):.4f} for t >= 1): c = {math.sqrt(c2):.6f} at delta {d:.4f}"
                  f" (a line of slope {s_hi} gives {math.sqrt(1-1/s_hi):.6f})", flush=True)

if __name__ == "__main__":
    part1(S, "conclusion of upper-slope-floor 2.1")
    part1(Fr(20000, 2722), "dual ceiling of the shipped kernel at n = 300 (probe: 2722/10000 fails)")
    part2()
