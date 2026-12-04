#!/usr/bin/env python3
"""Second, independent check of the grid certificate of upper-new-cover/NOTES.md, section 4.

Written from the text of NOTES.md by a verifier who neither wrote nor accepted the note.
It does not import or copy check.py or verify_independent.py.

For each row R in {100, 135, 32} and each center node i (0 <= i <= R*q/2, the other half
follows by the reflection j -> R*q - j), it finds grid charges a (floating point, untrusted),
rounds them to multiples of 2**-SA and then verifies with exact integers and Fractions that

    l = min_j ( s*z((j-i)/q) + (G a)_j ) > 0
    2*A*l - a^T G a - 2*s*pen(a) - s^2 c^2 sum_r e_r^2 / (beta*q) + 2*c*s^2*psi(i/q)
        > R + 2*c*s^2 + 14/1000

where A = R - 1 - 10**-5 and pen(a) is the largest correlation, over all integer translations
and both orientations, of a_j^+ * V_ij with the endpoint envelope e.

Usage:  second_grid.py R [first_center last_center]      (writes second_grid_R<R>.log lines to stdout)
"""
import sys
import time
from fractions import Fraction as Fr
from itertools import accumulate

import numpy as np
from scipy.linalg import cholesky_banded, cho_solve_banded

# ---------------------------------------------------------------- parameters of section 4
S_COEF = Fr(9749, 1000)
Q = 24
H = 7
BETA = Fr(8, 25)
C = Fr(13, 1000)
PROFILE = (1000, 825, 665, 515, 390, 275, 175, 85, 5, 0)   # heights/1000 at j/2, j = 0..9
SLACK = Fr(14, 1000)
SA = 40                       # charges are integers / 2**SA
HQ = H * Q                    # 168 grid steps in the broad tent

# ---------------------------------------------------------------- exact tables
def W_exact(k):
    """W(k/q) for an integer grid difference k."""
    k = abs(k)
    broad = (1 - BETA) / H * max(Fr(0), 1 - Fr(k, HQ))
    narrow = BETA * Q if k == 0 else Fr(0)
    return broad + narrow

def z_exact(k):
    w = W_exact(k)
    return w / 2 + min(w / 2, C)

def V_exact(k):
    """Upper ordinate for v at rounded index difference k."""
    return min(C, W_exact(max(0, abs(k) - 1)) / 2)

def P_exact(t):
    """Left endpoint profile at coordinate t/q (t an integer number of grid steps >= 0)."""
    half = Q // 2            # grid steps per profile interval of length 1/2
    j, f = divmod(t, half)
    if j >= len(PROFILE) - 1:
        return Fr(0)
    return Fr(PROFILE[j] * (half - f) + PROFILE[j + 1] * f, 1000 * half)

def envelope_exact():
    """e_r = P(max(0, r-2)/q) for r >= 0, as long as it is nonzero."""
    out = []
    r = 0
    while True:
        val = P_exact(max(0, r - 2))
        if val == 0:
            break
        out.append(val)
        r += 1
    return out

WD = 175 * 168               # W(k/q) * WD is an integer
ZD = 294000                  # z, V times ZD are integers
ED = 12000                   # envelope times ED is an integer
WN = [W_exact(k) * WD for k in range(HQ + 2)]
assert all(x.denominator == 1 for x in WN)
WN = [int(x) for x in WN]
assert WN[0] == 17 * 168 + 225792 and WN[1] == 17 * 167 and WN[HQ] == 0
ZN = [z_exact(k) * ZD for k in range(HQ + 2)]
VN = [V_exact(k) * ZD for k in range(HQ + 3)]
ENV = envelope_exact()
EN = [x * ED for x in ENV]
assert all(x.denominator == 1 for x in ZN + VN + EN)
ZN = [int(x) for x in ZN]
VN = [int(x) for x in VN]
EN = [int(x) for x in EN]
assert VN[HQ + 1] == 0 and VN[HQ] > 0 and ZN[HQ] == 0
SUM_E2 = sum(x * x for x in ENV)
S_NUM = 9749                 # s = S_NUM / 1000

def psi_exact(R, i):
    n = R * Q
    return P_exact(i) + P_exact(n - i)

# ---------------------------------------------------------------- exact evaluation
PACK = 160                   # bits per coefficient in the packed convolution

def pack(coeffs):
    out = 0
    for x in reversed(coeffs):
        out = (out << PACK) | x
    return out

EN_FWD = pack(EN)
EN_REV = pack(EN[::-1])
MASK = (1 << PACK) - 1

def max_coeff(prod, count):
    best = 0
    for _ in range(count):
        v = prod & MASK
        if v > best:
            best = v
        prod >>= PACK
    assert prod == 0
    return best

def exact_margin(R, i, alpha):
    """alpha: list of Python ints, a_j = alpha_j / 2**SA.  Returns (l, margin) as Fractions."""
    n = R * Q + 1
    assert len(alpha) == n
    # (G a)_j * WD * 2**SA = 225792*alpha_j + 17 * sum_k (168 - |j-k|)_+ alpha_k.
    # The overlap sum is a double sliding-window sum: with windows w_j = {j, .., j+167},
    # |w_j cap w_k| = (168 - |j-k|)_+.
    pad = [0] * (HQ - 1)
    ext = pad + alpha + pad                       # index t + (HQ-1) holds alpha_t
    pre = [0] + list(accumulate(ext))
    # c_t = sum_{k = t-167}^{t} alpha_k for t = 0 .. n+166
    cwin = [pre[t + HQ] - pre[t] for t in range(n + HQ - 1)]
    pre2 = [0] + list(accumulate(cwin))
    # overlap_j = sum_{t = j}^{j+167} c_t
    ov = [pre2[j + HQ] - pre2[j] for j in range(n)]
    ga = [225792 * alpha[j] + 17 * ov[j] for j in range(n)]          # over WD * 2**SA
    # potential: s*z + G a over the common denominator 1000*ZD*2**SA  (ZD = 10*WD)
    assert ZD == 10 * WD
    scale = 1 << SA
    lmin = None
    for j in range(n):
        d = abs(j - i)
        zn = ZN[d] if d <= HQ else 0
        val = S_NUM * zn * scale + 10000 * ga[j]
        if lmin is None or val < lmin:
            lmin = val
    l = Fr(lmin, 1000 * ZD * scale)
    energy = Fr(sum(x * y for x, y in zip(alpha, ga)), WD * scale * scale)
    # penalty: correlations of w_j = alpha_j^+ * V_{ij} with the envelope, both orientations
    lo = max(0, i - HQ)
    hi = min(n - 1, i + HQ)
    w = [(alpha[j] if alpha[j] > 0 else 0) * VN[abs(j - i)] for j in range(lo, hi + 1)]
    assert max(w) * sum(EN) < (1 << (PACK - 8))
    wp = pack(w)
    count = len(w) + len(EN) - 1
    best = max(max_coeff(wp * EN_FWD, count), max_coeff(wp * EN_REV, count))
    pen = Fr(best, scale * ZD * ED)
    A = R - 1 - Fr(1, 10 ** 5)
    s = S_COEF
    lower = (2 * A * l - energy - 2 * s * pen - s * s * C * C * SUM_E2 / (BETA * Q)
             + 2 * C * s * s * psi_exact(R, i))
    margin = lower - (R + 2 * C * s * s + SLACK)
    return l, margin

# ---------------------------------------------------------------- brute-force cross-check of the fast exact code
def exact_margin_slow(R, i, alpha):
    """Direct O(n^2) evaluation with Fractions; used on a small random test only."""
    n = R * Q + 1
    a = [Fr(x, 1 << SA) for x in alpha]
    ga = [sum(W_exact(j - k) * a[k] for k in range(max(0, j - HQ), min(n, j + HQ + 1)))
          for j in range(n)]
    l = min(S_COEF * z_exact(j - i) + ga[j] for j in range(n))
    energy = sum(a[j] * ga[j] for j in range(n))
    pen = Fr(0)
    for k in range(-len(ENV) - HQ - 5, n + len(ENV) + HQ + 5):
        for sign in (1, -1):
            tot = Fr(0)
            for j in range(max(0, i - HQ - 2), min(n, i + HQ + 3)):
                r = sign * (j - k)
                if 0 <= r < len(ENV) and a[j] > 0:
                    tot += a[j] * V_exact(j - i) * ENV[r]
            pen = max(pen, tot)
    A = R - 1 - Fr(1, 10 ** 5)
    s = S_COEF
    lower = (2 * A * l - energy - 2 * s * pen - s * s * C * C * SUM_E2 / (BETA * Q)
             + 2 * C * s * s * psi_exact(R, i))
    return l, lower - (R + 2 * C * s * s + SLACK)

# ---------------------------------------------------------------- floating-point proposer (untrusted)
class Proposer:
    def __init__(self, R):
        self.R = R
        self.n = n = R * Q + 1
        self.A = R - 1 - 1e-5
        self.s = float(S_COEF)
        self.c = float(C)
        self.wtab = np.zeros(n + HQ + 5)
        for k in range(HQ + 1):
            self.wtab[k] = float(W_exact(k))
        self.ztab = np.zeros(n + HQ + 5)
        self.vtab = np.zeros(n + HQ + 5)
        for k in range(HQ + 2):
            self.ztab[k] = float(z_exact(k))
        for k in range(HQ + 3):
            self.vtab[k] = float(V_exact(k))
        self.env = np.array([float(x) for x in ENV])
        self.full = np.arange(n)
        self.chol_full = self._factor(self.full)

    def _factor(self, idx):
        p = len(idx)
        ab = np.zeros((HQ + 1, p))
        ab[HQ, :] = self.wtab[0]
        for d in range(1, min(HQ, p - 1) + 1):
            ab[HQ - d, d:] = self.wtab[np.minimum(idx[d:] - idx[:-d], HQ + 1)]
        return cholesky_banded(ab, lower=False)

    def gmul(self, a):
        # G a by direct convolution with the symmetric kernel
        ker = np.concatenate([self.wtab[HQ:0:-1], self.wtab[:HQ + 1]])
        return np.convolve(a, ker, mode='same')

    def gsolve(self, b):
        return cho_solve_banded((self.chol_full, False), b)

    def qp(self, b, support=None, iters=200):
        """min u^T G u + 2 b^T u over u >= 0 with sum(u) = A.  Returns u, lambda, support."""
        n = self.n
        sup = np.ones(n, bool) if support is None else support.copy()
        for _ in range(iters):
            idx = np.flatnonzero(sup)
            ch = self._factor(idx)
            rhs = np.stack([np.ones(len(idx)), b[idx]], axis=1)
            sol = cho_solve_banded((ch, False), rhs)
            x, y = sol[:, 0], sol[:, 1]
            lam = (self.A + y.sum()) / x.sum()
            us = lam * x - y
            if us.min() < -1e-12:
                sup[idx[us < 0]] = False
                continue
            u = np.zeros(n)
            u[idx] = us
            g = self.gmul(u) + b
            viol = (~sup) & (g < lam - 1e-11)
            if not viol.any():
                return u, lam, sup
            sup |= viol
        return u, lam, sup

    def zvec(self, i):
        return self.s * self.ztab[np.abs(self.full - i)]

    def hvec(self, i, k, sign):
        r = sign * (self.full - k)
        ok = (r >= 0) & (r < len(self.env))
        h = np.zeros(self.n)
        h[ok] = self.env[r[ok]]
        return h * self.vtab[np.minimum(np.abs(self.full - i), HQ + 3)]

    def best_response(self, i, a):
        w = np.maximum(a, 0) * self.vtab[np.minimum(np.abs(self.full - i), HQ + 3)]
        m = len(self.env)
        # rightward piece with peak index k: sum_j w_j e_{j-k}
        fwd = np.correlate(w, self.env, mode='full')      # index t <-> k = t - (m-1)
        rev = np.correlate(w, self.env[::-1], mode='full')  # leftward: sum_j w_j e_{k-j}, k = t
        tf, tr = int(fwd.argmax()), int(rev.argmax())
        if fwd[tf] >= rev[tr]:
            return fwd[tf], tf - (m - 1), 1
        return rev[tr], tr, -1

    def value(self, i, a):
        pot = self.zvec(i) + self.gmul(a)
        l = pot.min()
        pen, k, sign = self.best_response(i, a)
        val = 2 * self.A * l - a @ self.gmul(a) - 2 * self.s * pen
        return val, k, sign

    def propose(self, i, rounds=12, warm=None):
        """Fictitious-play style search for a good witness; returns the best a found."""
        Z = self.zvec(i)
        best_val, best_a = -1e99, None
        atoms = {} if warm is None else dict(warm)
        sup = None
        hbar = np.zeros(self.n)
        total = sum(atoms.values())
        if total > 0:
            for (k, sign), wgt in atoms.items():
                hbar += wgt / total * self.hvec(i, k, sign)
        for t in range(rounds):
            u, lam, sup = self.qp(Z - self.s * hbar, sup)
            a = u - self.s * self.gsolve(hbar) if hbar.any() else u
            val, k, sign = self.value(i, a)
            if val > best_val:
                best_val, best_a = val, a
                best_atoms = dict(atoms)
            atoms[(k, sign)] = atoms.get((k, sign), 0.0) + 1.0
            total = sum(atoms.values())
            hbar = np.zeros(self.n)
            for (kk, sg), wgt in atoms.items():
                hbar += wgt / total * self.hvec(i, kk, sg)
        return best_a, best_val, best_atoms


def selftest():
    """Compare the fast exact evaluation with the direct one on a small artificial row."""
    import random
    rng = random.Random(1)
    R = 16
    n = R * Q + 1
    for i in (0, 5, 100, 192):
        alpha = [rng.randrange(-(1 << SA) // 50, (1 << SA) // 10) for _ in range(n)]
        fast = exact_margin(R, i, alpha)
        slow = exact_margin_slow(R, i, alpha)
        assert fast == slow, (i, fast, slow)
    print('selftest: fast exact evaluation agrees with the direct one on 4 random cases')
    # Negative controls at the tightest center (R = 32, node 12): the exact test must reject
    # charges that are not near the optimum, and must reject a smaller exceptional coefficient.
    R, i = 32, 12
    n = R * Q + 1
    prop = Proposer(R)
    a, _, _ = prop.propose(i)
    good = [int(round(float(x) * (1 << SA))) for x in a]
    l, margin = exact_margin(R, i, good)
    assert l > 0 and margin > 0
    assert (l, margin) == exact_margin_slow(R, i, good)
    print('selftest: at R=32, node 12 the direct evaluation of the real witness gives the same '
          'l and margin, as exact fractions')
    flat =[int((R - 1) * (1 << SA)) // n] * n
    l1, m1 = exact_margin(R, i, flat)
    assert m1 < 0
    zero = [0] * n
    l2, m2 = exact_margin(R, i, zero)
    assert l2 == 0 and m2 < 0
    scaled = [x * 11 // 10 for x in good]
    l3, m3 = exact_margin(R, i, scaled)
    assert m3 < 0
    print(f'selftest: negative controls at R=32, node 12: proposer charges {float(margin):.6f} > 0; '
          f'uniform charges {float(m1):.3f}, zero charges {float(m2):.3f}, '
          f'charges scaled by 1.1 {float(m3):.3f}, all rejected')


def main():
    if sys.argv[1] == 'selftest':
        selftest()
        return
    R = int(sys.argv[1])
    n = R * Q + 1
    half = (R * Q) // 2
    first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    last = int(sys.argv[3]) if len(sys.argv) > 3 else half
    rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 12
    prop = Proposer(R)
    worst = None
    t0 = time.time()
    warm = None
    for i in range(first, last + 1):
        a, fval, atoms = prop.propose(i, rounds=rounds, warm=warm)
        alpha = [int(round(float(x) * (1 << SA))) for x in a]
        l, margin = exact_margin(R, i, alpha)
        ok = l > 0 and margin > 0
        print(f'R={R} center={i} l={float(l):.6f} margin={float(margin):.6f} '
              f'{"OK" if ok else "FAIL"} t={time.time() - t0:.0f}s', flush=True)
        if worst is None or margin < worst[0]:
            worst = (margin, i)
        # warm start the next center with the atoms shifted by one node
        warm = {(k + 1, sg): w for (k, sg), w in atoms.items()} if atoms else None
    print(f'R={R} centers {first}..{last}: least margin {float(worst[0]):.6f} at center {worst[1]}')


if __name__ == '__main__':
    main()
