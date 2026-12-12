"""Float (exploration): what the per-centre kernel route could give at best, through the
Legendre-transform program of upper-new-lever Proposition A1 (best_c of lever_a.py).

The boundary is G(t) = t*B(1/t)/2 with B the exact ceilings of exact_ceiling.py at the checked
radii, linearly interpolated in R (B(R) for R > 10/3 is held at its value at 10/3), and the
counting curve of upper-slope2 (2) on [4/5,1] where it is better; the cap for t >= 1 is 1 - G(1).
For comparison the same program on the slope that each single ceiling would give as a line.
"""
import math
import os
import sys
import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'upper-new-lever'))
import lever_a as LA

# exact ceilings (exact_ceiling.py, D = 24 adversaries; R = 5/4 also D = 48)
CEIL = [(1.0, 5963 / 20000), (1.25, 7643 / 25000), (1.5, 15653 / 50000), (2.0, 32137 / 100000),
        (2.5, 16327 / 50000), (10 / 3, 8303 / 25000)]
Rs = np.array([r for r, _ in CEIL])
Bs = np.array([b for _, b in CEIL])


def B(R):
    return float(np.interp(R, Rs, Bs))        # constant beyond the end points


def G_ceiling(t):
    if t <= 0:
        return 0.0
    b = min(t, 1.0)
    g = b * B(1 / b) / 2
    return max(g, 1 - LA.xc(b)) if b > 0.8 else g


if __name__ == '__main__':
    deltas = np.linspace(0.05, 0.40, 3501)
    s = float(LA.S)
    print(f"current region (slope {s:.5f}, counting on [4/5,1]): c = sqrt(1-1/s) = {math.sqrt(1 - 1/s):.6f}")
    c2, d = LA.best_c(G_ceiling, 0.0, deltas)
    print(f"ideal per-centre kernel route (ceilings B(R)): cap x <= {1 - G_ceiling(1.0):.4f};"
          f" c >= {math.sqrt(c2):.6f} at delta {d:.4f}")
    for R, b in CEIL:
        sl = 2 / b
        print(f"  R={R:.4f} (b={1/R:.3f}): beta <= {b:.5f}, local slope >= {sl:.4f}")
