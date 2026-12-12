"""Exact check (Fractions): the per-centre route over EVERY radius R and outsider mass u <= t.

The route gives, for an outsider mass u <= min(1, t) and a radius R of its choice, one
constraint 2(1 - x) >= u [beta(R) - (R - 1/u)^2 / R] (upper-new-lever, "Using every radius").
A witness (pi, G) at radius r with exact ceiling B (exact_ceiling.certify: Phi_G(U_w) <= B
for all w) and mean test mass M = sum G / D = (r - C)/2 has energy + row terms <= B - C for
every admissible kernel. Put H = r (B - C). Dilating the witness to radius R and multiplying
every test density by alpha > 0 gives (NOTES.md, Proposition 3)
    beta(R) <= R - 2 alpha M + max(alpha, alpha^2) H / R,
and with alpha = 1/(u sqrt H) if u^2 H <= 1, alpha = 1/(u^2 H) otherwise, for every R > 0,
    u [beta(R) - (R - 1/u)^2 / R] <= 2 (1 - X_w(u)),
    X_w(u) = M / sqrt(H) (u^2 H <= 1),   X_w(u) = M / (u H) (u^2 H >= 1).
X_w is nonincreasing in u, so at t the route proves at most x <= X(t) := max_w X_w(t), and
it cannot prove x <= 1 - g at t when X(t) > 1 - g. All comparisons below are exact
(squares of rationals). Usage: python3 -B allr_obstruction.py adv_*.npz mesh/adv_*.npz
"""
import math
import sys
from fractions import Fraction as F

import exact_ceiling as EC

S = F(2880000, 391819)                      # slope of upper-slope-floor 2.1 ((TS))
T0 = F(3, 10)


def G_target(sigma):
    """Boundary of the row 'slope sigma from t = 0.3' in upper-new-lever: x <= 1 - G(t)."""
    return lambda t: T0 / S + (t - T0) / sigma if t >= T0 else t / S


def witnesses(paths):
    out = []
    for p in paths:
        R, D, C, B = EC.certify(p, verbose=False)
        M, H = (R - C) / 2, R * (B - C)
        assert M > 0 and H > 0
        out.append(dict(path=p, r=R, D=D, B=B, M=M, H=H))
    return out


def X_exceeds(w, t, x):
    """Exact: X_w(t) > x (x > 0)."""
    if t * t * w['H'] <= 1:
        return w['M'] ** 2 > x * x * w['H']
    return w['M'] > x * t * w['H']


def X_float(w, t):
    M, H = float(w['M']), float(w['H'])
    return M / math.sqrt(H) if t * t * H <= 1 else M / (t * H)


def best_w(ws, t):
    return max(ws, key=lambda w: X_float(w, t))


def cover(ws, Gt, t_hi, step=F(1, 10 ** 6)):
    """Greedy exact cover of [t_lo, t_hi] by intervals [a, b] with X_w(b) > 1 - Gt(a) for one w.
    X_w is nonincreasing and 1 - Gt is decreasing, so then X(t) > 1 - Gt(t) on [a, b]."""
    b, pieces = t_hi, []
    for _ in range(20000):
        w = best_w(ws, float(b))
        xb = X_float(w, float(b))
        # least a with 1 - Gt(a) < xb, rounded up to the grid, then checked exactly
        a = F(math.ceil((T0 + (1 - xb - float(T0 / S)) * float(sig_of[Gt])) / step) + 2) * step
        a = max(a, T0)
        if a >= b or not X_exceeds(w, b, 1 - Gt(a)):
            break
        pieces.append((a, b, w['r']))
        if a == T0:
            break
        b = a
    return pieces


sig_of = {}


def main():
    ws = witnesses(sys.argv[1:])
    ws.sort(key=lambda w: w['r'])
    print("witnesses (exact ceilings re-checked): r, B, M, H, X = M/sqrt(H) for u <= 1/sqrt(H)")
    for w in ws:
        print(f"  r={str(w['r']):>5} D={w['D']}: B={float(w['B']):.5f} M={float(w['M']):.6f}"
              f" H={float(w['H']):.5f}  X={X_float(w, 0):.8f} for u <= {1 / math.sqrt(float(w['H'])):.5f};"
              f" G-ceiling 1-X={1 - X_float(w, 0):.5f} (matched B/(2r)={float(w['B'] / (2 * w['r'])):.5f})")
    print("\nall-R ceiling on the route's boundary, G(t) <= 1 - X(t), against the slope rows:")
    targets = {s: G_target(F(s)) for s in (4, 5, 6)}
    for s, g in targets.items():
        sig_of[g] = s
    for t in (F(1), F(9, 10), F(4, 5), F(2, 3), F(1, 2), F(2, 5), F(7, 20), F(3, 10)):
        w = best_w(ws, float(t))
        row = [f"t={str(t):>5}: 1-X={1 - X_float(w, float(t)):.5f} (w r={str(w['r'])})"]
        for s, g in targets.items():
            ex = any(X_exceeds(v, t, 1 - g(t)) for v in ws)
            row.append(f"slope{s} needs {float(g(t)):.5f}: {'EXCLUDED' if ex else 'not excluded'}")
        print("  " + "; ".join(row))
    for s, g in targets.items():
        pcs = cover(ws, g, F(1))
        if not pcs:
            print(f"slope {s} from t=0.3: no exact exclusion interval below t=1")
            continue
        lo = pcs[-1][0]
        print(f"EXACT: slope {s} from t=0.3 is out of reach of the per-centre route for every t in"
              f" [{lo}, 1] = [{float(lo):.6f}, 1], every R > 0 and every u <= t ({len(pcs)} intervals)")


if __name__ == '__main__':
    main()
