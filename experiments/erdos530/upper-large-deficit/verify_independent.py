"""Independent recomputation of the 43 certificate rows of NOTES.md (section 4).

Reads only the row parameters (TESTS) from check.py. Everything else is computed
here by a different method:

* g_+, g_-, p are evaluated exactly (Fractions); every integral of z_t, z_t^2,
  z_t * p_n, p, p_n^2 is computed exactly, piece by piece between all
  breakpoints, with Boole's rule (exact for polynomials of degree <= 5;
  the integrands are piecewise of degree <= 4).
* For a cell t in [t0, t1] (t = y_x / tau), the bounds use monotonicity:
    I  >= G+(min(H, n-t1)) + G-(min(H, t0)),   I <= G+(min(H, n-t0)) + G-(min(H, t1)),
    I2 <= G2+(min(H, n-t0)) + G2-(min(H, t1)),
    J  >= int_0^{min(H,n-t1)} g+(v) [p(t1+v) + p(n-t0-v)] dv
        + int_0^{min(H,t0)}  g-(v) [p(t1-v) + p(n-t0+v)] dv,
  since p is nonincreasing and every integrand is nonnegative.
  Uniform rows (any n >= R >= 2H) drop the right-boundary terms of J, use
  positive length H, P_2 = 2 int p^2, and a last cell t >= H with J >= 0.
* Cells start at width 1 and are bisected adaptively until (7) beats (6).

Run from anywhere: python3 verify_independent.py
"""

import os
import runpy
from fractions import Fraction as F
from math import isqrt

HERE = os.path.dirname(os.path.abspath(__file__))
TESTS = runpy.run_path(os.path.join(HERE, "check.py"))["TESTS"]

EPS = F(1, 10**5)
D0 = 10**14
SIGMA = F(1, 1000)
R_CUT = F(1, 10**4)
MIN_WIDTH = F(1, 2**14)


def gfun(w):
    """min_{j>=1} (j - 1 + w/j) exactly."""
    if w <= 0:
        return F(0)
    # smallest j with w <= j(j+1)
    j = max(1, (isqrt(4 * w.numerator // w.denominator + 1) - 1) // 2)
    while j * (j + 1) < w:
        j += 1
    while j > 1 and (j - 1) * j >= w:
        j -= 1
    best = j - 1 + w / j
    # sanity: neighbours are no better
    for jj in (j - 1, j + 1):
        if jj >= 1:
            assert jj - 1 + w / jj >= best
    return best


class Row:
    def __init__(self, t):
        self.R = F(t.inverse_deficit)
        self.s = t.half_size
        self.uniform = t.uniform
        lam = [F(x) for x in t.lengths.split()]
        c = [F(x) for x in t.weights.split()]
        b = [F(x) for x in t.reverse_weight.split()]
        if len(b) == 1:
            b = b * len(lam)
        a = [F(x) for x in t.ramps.split()]
        assert len(lam) == len(c) == len(b) == len(a)
        # p >= 0 nonincreasing and w_+-, g_+- >= 0 nonincreasing need exactly these signs;
        # a_i > 1 or beta_i > 1 (rows 15, 13, 25/2) are allowed by the derivation.
        assert all(x > 0 for x in lam + c) and all(x >= 0 for x in a + b)
        self.lam, self.c, self.b, self.a = lam, c, b, a
        self.H = max(lam)
        self.tau = 1 / self.R
        assert self.tau * self.H <= 1 and self.H <= self.R
        if self.uniform:
            assert 2 * self.H <= self.R
        self.d = [ci * (1 + bi) for ci, bi in zip(c, b)]
        # breakpoints of w_+, w_- (at lambda_i) and of g (where w = j(j+1))
        self.bp_plus = self._g_breaks(lambda v: self.w(v, False))
        self.bp_minus = self._g_breaks(lambda v: self.w(v, True))
        self.bp_p = sorted(set(lam))

    def w(self, v, minus):
        tot = F(0)
        for li, ci, bi in zip(self.lam, self.c, self.b):
            if v < li:
                tot += (ci * bi if minus else ci) * (1 - v / li)
        return tot

    def g(self, v, minus):
        return gfun(self.w(v, minus))

    def p(self, u):
        tot = F(0)
        for li, di, ai in zip(self.lam, self.d, self.a):
            if u < li:
                tot += di * ai * (li - u) ** 2 / (2 * li)
        return tot

    def _g_breaks(self, wf):
        pts = sorted(set([F(0)] + self.lam))
        out = set(pts)
        for lo, hi in zip(pts, pts[1:]):
            wlo, whi = wf(lo), wf(hi)  # w linear and nonincreasing on [lo, hi]
            if wlo == whi:
                continue
            j = 1
            while j * (j + 1) <= wlo:
                if j * (j + 1) >= whi:
                    v = lo + (wlo - j * (j + 1)) / (wlo - whi) * (hi - lo)
                    out.add(v)
                j += 1
        return sorted(out)


def boole(fun, lo, hi):
    if hi <= lo:
        return F(0)

    h = (hi - lo) / 4
    ys = [fun(lo + k * h) for k in range(5)]
    return 2 * h / 45 * (7 * ys[0] + 32 * ys[1] + 12 * ys[2] + 32 * ys[3] + 7 * ys[4])


def integrate(fun, lo, hi, breaks):
    if hi <= lo:
        return F(0)
    pts = sorted(set([lo, hi] + [x for x in breaks if lo < x < hi]))
    return sum((boole(fun, x, y) for x, y in zip(pts, pts[1:])), F(0))


def check_row(row):
    R, s, tau, H = row.R, row.s, row.tau, row.H
    n = R  # fixed rows: n = R exactly; uniform rows: n >= R handled separately
    gp = lambda v: row.g(v, False)
    gm = lambda v: row.g(v, True)
    g_star = max(gp(F(0)), gm(F(0)))
    C0 = sum(row.d)
    C1 = sum(di * li for di, li in zip(row.d, row.lam))
    C2 = sum(di * li**2 * (F(1, 6) + (1 - ai) ** 2 / 3)
             for di, li, ai in zip(row.d, row.lam, row.a))
    P1 = 2 * integrate(row.p, F(0), H, row.bp_p)
    assert P1 == sum(di * ai * li**2 / 3 for di, ai, li in zip(row.d, row.a, row.lam))
    p0 = row.p(F(0))
    V_star = 4 * g_star + 2 * p0 / s
    # host and smoothing constants of section 3
    assert EPS**2 + 1 / (D0 * EPS**2) + F(1, D0) < SIGMA
    assert 2 * (2 + SIGMA) < 9
    E0 = V_star * (2 * EPS**2 + 3 * EPS) + C0 / (2 * s * D0)
    k_lo = 1 - tau
    if row.uniform:
        k_hi = F(1)
        cost = (C1 * 1 + C2) / s
        vfac = 2 + SIGMA
        P2 = 2 * integrate(lambda u: row.p(u) ** 2, F(0), H, row.bp_p)
    else:
        k_hi = 1 - tau + F(1, D0)
        cost = (C1 * (1 - tau / 2) + k_hi**2 * C2) / s
        vfac = 2 - tau + SIGMA
        bpn = sorted(set(row.bp_p + [n - x for x in row.bp_p]))
        P2 = integrate(lambda u: (row.p(u) + row.p(n - u)) ** 2, F(0), n, bpn)
    base = -cost - s - R_CUT * g_star - E0

    cacheG = {}

    def G(L, minus, sq):
        key = (L, minus, sq)
        if key not in cacheG:
            f = gm if minus else gp
            bp = row.bp_minus if minus else row.bp_plus
            cacheG[key] = integrate((lambda v: f(v) ** 2) if sq else f, F(0), L, bp)
        return cacheG[key]

    def cell_ok(t0, t1, far=False):
        if row.uniform:
            Lp_lo = Lp_hi = H
        else:
            Lp_lo, Lp_hi = min(H, n - t1), min(H, n - t0)
        Lm_lo, Lm_hi = min(H, t0), min(H, t1)
        I_lo = G(Lp_lo, False, False) + G(Lm_lo, True, False)
        I_hi = G(Lp_hi, False, False) + G(Lm_hi, True, False)
        I2_hi = G(Lp_hi, False, True) + G(Lm_hi, True, True)
        J_lo = F(0)
        if not far:
            bpp = row.bp_plus + [x - t1 for x in row.bp_p] + [n - t0 - x for x in row.bp_p]
            bpm = row.bp_minus + [t1 - x for x in row.bp_p] + [x - n + t0 for x in row.bp_p]
            if row.uniform:
                fp = lambda v: gp(v) * row.p(t1 + v)
                fm = lambda v: gm(v) * row.p(t1 - v)
            else:
                fp = lambda v: gp(v) * (row.p(t1 + v) + row.p(n - t0 - v))
                fm = lambda v: gm(v) * (row.p(t1 - v) + row.p(n - t0 + v))
            J_lo = integrate(fp, F(0), Lp_lo, bpp) + integrate(fm, F(0), Lm_lo, bpm)
        V = I2_hi + k_hi**2 * P2 / s**2 - 2 * k_lo * J_lo / s
        if not row.uniform:
            lo_, hi_ = I_lo - k_hi * P1 / s, I_hi - k_lo * P1 / s
            dist = max(F(0), lo_, -hi_)
            V -= tau * dist**2
        A0 = k_lo * I_lo + base
        if A0 <= 0:
            return False, None
        return A0**2 > vfac * max(V, F(0)), A0**2 - vfac * max(V, F(0))

    top = H if row.uniform else n / 2
    stack = []
    x = F(0)
    while x < top:
        y = min(top, x + 1)
        stack.append((x, y))
        x = y
    worst, ncells = None, 0
    while stack:
        t0, t1 = stack.pop()
        ok, marg = cell_ok(t0, t1)
        if ok:
            ncells += 1
            if worst is None or marg < worst[0]:
                worst = (marg, t0, t1)
            continue
        if t1 - t0 <= MIN_WIDTH:
            return f"FAIL R={R} s={s} at t in [{float(t0)}, {float(t1)}]"
        mid = (t0 + t1) / 2
        stack += [(t0, mid), (mid, t1)]
    if row.uniform:
        ok, marg = cell_ok(H, H, far=True)
        if not ok:
            return f"FAIL R={R} s={s} far cell"
        if marg < worst[0]:
            worst = (marg, H, None)
    return (f"R={str(R):>4} s={s:4d} ok: {ncells} cells, min squared margin "
            f"{float(worst[0]):.3f} at t~{float(worst[1]):.4f}, g*={float(g_star):.4f}, E0={float(E0):.3e}")


def covering():
    rows = [(F(t.inverse_deficit), t.half_size, t.uniform) for t in TESTS]
    K, prev = {}, None
    for R, s, uni in rows:
        if uni:
            K[R] = F(2 * s)
        else:
            assert prev is not None and R < prev
            K[R] = max(K[prev], 2 * s * prev / R)
        prev = R
    return K


if __name__ == "__main__":
    import sys
    sel = sys.argv[1:]
    fails = 0
    for t in TESTS:
        if sel and str(t.inverse_deficit) not in sel:
            continue
        out = check_row(Row(t))
        fails += out.startswith("FAIL")
        print(out, flush=True)
    K = covering()
    for R in (F(100), F(50), F(25), F(25, 2)):
        print(f"uniform K through tau=1/{R}: {K[R]} = {float(K[R]):.3f}")
    print("rows checked:", len(TESTS), "failures:", fails)
