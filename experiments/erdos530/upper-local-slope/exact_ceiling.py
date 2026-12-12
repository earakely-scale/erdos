"""Exact check (Fractions): a kernel-free ceiling for the per-centre energy inequality (5).

Input: adv_R{R}_D{D}.npz written by opt_adversary.py (cell probabilities pi and a symmetric
nonnegative matrix G; nu_c = G[c,:]/pi_c is the test density, constant on cells of length 1/D,
used for every centre u in cell c). The floats are rounded to multiples of 1e-9, G is mirrored
from its upper triangle (so it is exactly symmetric) and pi is renormalized exactly.

For the uniform kernel U_w, w = omega/D, the averaged excess is (NOTES.md, Prop. 1)
    Phi(omega) = C + (1/(2 omega)) * sum_k a_k q_k(omega),
    C   = R - (2/D) sum_{c,j} G[c,j],
    a_k = (1/D) sum_c sum_{|i-j|=k} G[c,i] G[c,j] / pi_c  +  sum_{|c-j|=k} G[c,j],
    q_k(omega) = measure of {(a,b) in [0,1]^2 : |k + b - a| < omega}.
On each interval omega in [m, m+1] every q_k is a quadratic polynomial, so the claim
Phi(omega) <= B for all omega > 0 is checked exactly as min of a quadratic on each interval;
for omega >= N all q_k = 1 and the left side is constant in omega times 1/omega.
Usage: python3 -B exact_ceiling.py adv_R1.25_D24.npz [B]
"""
import sys
from fractions import Fraction as F
import numpy as np

SCALE = 10 ** 9


def load(path):
    z = np.load(path)
    Gf, pif = z['G'], z['pi']
    N = len(pif)
    G = [[F(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            v = F(max(0, int(round(float(Gf[i, j]) * SCALE))), SCALE)
            G[i][j] = G[j][i] = v
    p = [F(max(1, int(round(float(x) * SCALE))), SCALE) for x in pif]
    s = sum(p)
    return G, [x / s for x in p]


def q_coeffs(k, m):
    """Coefficients (c0,c1,c2) of q_k(omega) for omega in [m, m+1]."""
    if k == 0:
        if m == 0:
            return (F(0), F(2), F(-1))          # 2w - w^2
        return (F(1), F(0), F(0))
    d = m - k
    if d >= 1:
        return (F(1), F(0), F(0))
    if d <= -2:
        return (F(0), F(0), F(0))
    if d == -1:                                  # x = w - k in [-1,0]: (w - k + 1)^2 / 2
        a = F(1 - k)
        return (a * a / 2, a, F(1, 2))
    b = F(k + 1)                                 # d == 0: x in [0,1]: 1 - (1 - x)^2/2, 1-x = (k+1) - w
    return (1 - b * b / 2, b, F(-1, 2))


def certify(path, B=None, verbose=True):
    """Check Phi_G(U_w) <= B for every w > 0 exactly; return (R, D, C, B)."""
    R = F(path.split('_R')[1].split('_D')[0]).limit_denominator(1000)
    D = int(path.split('_D')[1].split('.npz')[0])
    G, pi = load(path)
    N = len(pi)
    assert F(N, D) == R, (N, D, R)
    C = R - F(2, D) * sum(sum(row) for row in G)
    a = [F(0)] * N
    for c in range(N):
        row = G[c]
        nz = [(i, row[i]) for i in range(N) if row[i]]
        inv = 1 / pi[c]
        for x, (i, gi) in enumerate(nz):
            a[0] += gi * gi * inv / D
            for j, gj in nz[x + 1:]:
                a[j - i] += 2 * gi * gj * inv / D
        for j, gj in nz:
            a[abs(c - j)] += gj
    # exact maximum of Phi on each interval via vertex/endpoint evaluation of P/omega:
    best = None
    pieces = []
    for m in range(N):
        c0 = c1 = c2 = F(0)
        for k in range(N):
            if a[k] == 0:
                continue
            q0, q1, q2 = q_coeffs(k, m)
            c0 += a[k] * q0; c1 += a[k] * q1; c2 += a[k] * q2
        pieces.append((m, c0, c1, c2))
        # Phi = C + (c0 + c1 w + c2 w^2)/(2w); stationary where c2 w^2 = c0
        cands = [F(m + 1)] + ([F(m)] if m > 0 else [])
        for w in cands:
            v = C + (c0 + c1 * w + c2 * w * w) / (2 * w)
            if best is None or v > best[0]:
                best = (v, w)
        if m == 0:                               # limit omega -> 0+ (c0 = 0): the delta kernel
            assert c0 == 0
            v = C + c1 / 2
            if v > best[0]:
                best = (v, F(0))
        if c2 != 0 and c0 / c2 > 0:
            r = float((c0 / c2)) ** 0.5
            if m < r < m + 1:
                v = C + (c0 / r + float(c1) + float(c2) * r) / 2
                if v > float(best[0]):
                    best = (F(v), F(r))
    if B is not None:
        B = F(B)
    else:
        B = F(int(float(best[0]) * 10 ** 5) + 1, 10 ** 5)
    assert B > C
    # exact check: f(w) = 2w(B - C) - P(w) >= 0 on every [m, m+1]; f(0) = 0 on the first piece
    for m, c0, c1, c2 in pieces:
        f0, f1, f2 = -c0, 2 * (B - C) - c1, -c2
        lo, hi = F(m), F(m + 1)
        pts = [lo, hi]
        if f2 != 0:
            v = -f1 / (2 * f2)
            if lo < v < hi:
                pts.append(v)
        for w in pts:
            assert f0 + f1 * w + f2 * w * w >= 0, (m, w)
    # omega >= N: P constant = sum a_k, f increasing since B > C; covered by the endpoint omega = N
    assert all(q_coeffs(k, N) == (1, 0, 0) for k in range(N))
    if verbose:
        print(f"R={R} D={D} N={N}: C={float(C):.6f}, sup_w Phi ~ {float(best[0]):.6f} at w={float(best[1]) / D:.5f}")
        print(f"  EXACT: Phi(U_w) <= {B} = {float(B):.5f} for every w > 0  =>  beta(R) <= {float(B):.5f},"
                  f" slope >= 2/B = {float(2 / B):.4f}")
    return R, D, C, B


def main():
    certify(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)


if __name__ == '__main__':
    main()
