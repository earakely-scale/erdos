"""Float (exploration): the deletion program of upper-new-lever Proposition A1 on the all-R
ceiling of allr_obstruction.py, instead of the matched-radius interpolation of ceiling_limit.py.

For every outsider mass u <= t and every radius R, the per-centre route proves at most
x <= X(t) = max_w X_w(t) (allr_obstruction.py, exact witnesses). So its boundary satisfies
G(t) <= 1 - X(t) for every t, with no interpolation in R and no extrapolation below the last
witness (there 1 - X(t) is constant in t, which only helps the route). The counting curve is
used on [4/5, 1] where it is better. Only the program itself is in floats.
Usage: python3 -B allr_limit.py adv_*.npz mesh/adv_*.npz
"""
import math
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import allr_obstruction as AR
import ceiling_limit as CL
import ceiling_limit_cap as CC

LA = CL.LA


def make_G(ws):
    def G(t):
        if t <= 0:
            return 0.0
        b = min(t, 1.0)
        g = 1 - max(AR.X_float(w, b) for w in ws)
        return max(g, 1 - LA.xc(b)) if b > 0.8 else g
    return G


def main():
    ws = AR.witnesses(sys.argv[1:])
    print(f"{len(ws)} witnesses, r = {', '.join(str(w['r']) for w in sorted(ws, key=lambda w: w['r']))}")
    d_old = np.linspace(0.05, 0.40, 3501)
    d_cap = np.linspace(0.10, 0.45, 3501)
    c2, d = LA.best_c(CL.G_ceiling, 0.0, d_old)
    print(f"matched radius R = 1/b, B interpolated (ceiling_limit.py): old counting cap: c >= {math.sqrt(c2):.6f}"
          f" at delta {d:.4f}")
    c, d, k = CC.best(CL.G_ceiling, d_cap)
    print(f"  same with the upper-cap inequality: c >= {c:.6f} at delta {d:.4f}, kappa {k:.5f}")
    G = make_G(ws)
    c2, d = LA.best_c(G, 0.0, d_old)
    print(f"every R and u <= t, G(t) = 1 - X(t): old counting cap x <= {1 - G(1.0):.4f}:"
          f" c >= {math.sqrt(c2):.6f} at delta {d:.4f}")
    c, d, k = CC.best(G, d_cap)
    print(f"  same with the upper-cap inequality: c >= {c:.6f} at delta {d:.4f}, kappa {k:.5f}")


if __name__ == '__main__':
    main()
