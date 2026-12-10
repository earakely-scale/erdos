"""Exploration (floats): levers (a) and (c) combined.

The proven region of upper-slope-floor 2.1 (slope s up to t = 4/5, then the counting curve, cap for
t >= 1) is kept.  A hypothetical weighted deletion lemma charges q*delta*phi per outsider, with
phi = 1 on pairs with t < t1 and phi = phi0(delta) on pairs with t >= t1.  The program of lever (a)
is solved on a grid exactly as in lever_a.py Part 2, with t replaced by phi(t) t.
"""
import math
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lever_a  # noqa: E402  (only its helper functions; its main() is guarded)

S = float(lever_a.S)


def G_proven(t):
    g = min(t, 0.8) / S
    return max(g, 1 - lever_a.xc(t)) if t > 0.8 else g


def best_c(phi0, t1, deltas, cap=None):
    # cap: hypothetical bound x <= cap for pairs with t >= 1 (None: the proven counting cap)
    kmin = 1 - G_proven(1.0) if cap is None else cap
    ts = np.linspace(0, 1, 4001)
    xs = np.array([1 - G_proven(t) for t in ts])
    best = (9, None)
    for d in deltas:
        p0 = phi0(d)
        ts_eff = np.where(ts >= t1, p0 * ts, ts)
        k = lever_a.kappa_of(d, xs, ts_eff, kmin)
        c2 = k * k / (1 - d)
        if c2 < best[0]:
            best = (c2, d)
    return best


def main():
    deltas = np.linspace(0.05, 0.40, 3501)
    cap0 = 1 - G_proven(1.0)
    print(f"proven cap for t >= 1: x <= {cap0:.6f}; floor sqrt(cap) = {math.sqrt(cap0):.6f}")
    structures = [
        ("phi0 = 1 (Lemma 2)", lambda d: 1.0),
        ("phi0 = 0.75", lambda d: 0.75),
        ("fibre triangles (1+delta)/2", lambda d: (1 + d) / 2),
        ("long shared paths 1/(1+q)", lambda d: 1 / (2 - d)),
        ("phi0 = 0.5", lambda d: 0.5),
    ]
    for cap in (None, 0.82, 0.81, 0.80):
        label = f"proven cap {cap0:.4f}" if cap is None else f"hypothetical cap {cap}"
        print(f"c from the program, {label} for t >= 1: phi = 1 for t < t1, phi0 for t >= t1")
        print(f"  {'structure':32s} " + " ".join(f"t1={t1:<6}" for t1 in (0.0, 0.3, 0.45, 0.579)))
        for name, phi0 in structures:
            row = []
            for t1 in (0.0, 0.3, 0.45, 0.579):
                c2, d = best_c(phi0, t1, deltas, cap)
                row.append(f"{math.sqrt(c2):.5f}  ")
            print(f"  {name:32s} " + " ".join(row), flush=True)


if __name__ == "__main__":
    main()
