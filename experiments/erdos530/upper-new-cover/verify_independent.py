"""Independent exact recomputation for upper-new-cover/NOTES.md.

Written from the formulas in NOTES.md (sections 1-5), not from check.py,
which is neither imported nor read by this program.

Routes that differ from check.py:
  * every node 0..Rq is certified separately (no reflection shortcut);
  * charges come from an own active-set solve with a dense inverse and are
    rounded to multiples of 2^-32 (any charges that pass are valid);
  * (Ga)_j is a direct windowed sum (exact int64 convolution with an a-priori
    overflow bound, cross-checked against a pure-Python double loop);
  * the envelope correlation is an explicit loop over every translate and
    both orientations with Python integers;
  * the section-5 comparisons are evaluated twice: by the note's rational
    shortcuts and by 60-digit mpmath evaluation of the displayed expressions.

Run from the repository root:
  OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-new-cover/verify_independent.py
"""

import sys
import time
from fractions import Fraction as Fr
from math import lcm
from operator import mul

import numpy as np

T0 = time.time()
FAILS = []


def say(*a):
    print(*a, flush=True)


def check(name, ok, detail=""):
    say(("PASS " if ok else "FAIL ") + name + (("  [" + detail + "]") if detail else ""))
    if not ok:
        FAILS.append(name)
    return ok


# ---------------------------------------------------------------- parameters
S_ = Fr(9749, 1000)
Q_ = 24
H_ = 7
BETA = Fr(8, 25)
C_ = Fr(13, 1000)
HEIGHTS = (1000, 825, 665, 515, 390, 275, 175, 85, 5, 0)   # at coordinates j/2
EPS = Fr(1, 1250)
COUNT_ERR = Fr(14, 1000)
MASS_ERR = Fr(1, 10**5)
SCALE = 2**32
SPAN = Q_ * H_            # 168 grid steps in the broad tent


def W(y):
    """The kernel of section 4: broad tent (width H, area 1-beta) plus
    narrow tent (width 1/q, area beta)."""
    y = abs(Fr(y))
    broad = (1 - BETA) / H_ * max(Fr(0), 1 - y / H_)
    narrow = BETA * Q_ * max(Fr(0), 1 - y * Q_)
    return broad + narrow


def profile(y):
    """Left endpoint profile: piecewise linear through HEIGHTS/1000 at j/2,
    zero past 9/2; zero for negative arguments."""
    y = Fr(y)
    if y < 0 or y >= Fr(9, 2):
        return Fr(0)
    j = int(y * 2)
    f = y * 2 - j
    return (HEIGHTS[j] * (1 - f) + HEIGHTS[j + 1] * f) / 1000


def psi(y, R):
    y = Fr(y)
    if y < 0 or y > R:
        return Fr(0)
    return profile(y) + profile(R - y)


def structural_checks():
    say("== structural checks of the kernel, profile and rounding ==")
    # integral of W: tent areas height*width
    area = (1 - BETA) / H_ * H_ + BETA * Q_ * Fr(1, Q_)
    check("integral of W equals 1", area == 1)
    # also as an exact trapezoid sum on the grid (W affine on each cell)
    trap = sum((W(Fr(j, Q_)) + W(Fr(j + 1, Q_))) / 2 / Q_ for j in range(-SPAN - 2, SPAN + 2))
    check("trapezoid integral of W on the grid equals 1", trap == 1)
    ok = all(W(Fr(2 * j + 1, 2 * Q_)) == (W(Fr(j, Q_)) + W(Fr(j + 1, Q_))) / 2
             and W(Fr(4 * j + 1, 4 * Q_)) == (3 * W(Fr(j, Q_)) + W(Fr(j + 1, Q_))) / 4
             for j in range(-SPAN - 3, SPAN + 3))
    check("W is affine on every grid cell (midpoint and quarter-point test)", ok)
    check("W nonincreasing on the positive grid and supported in [-H,H]",
          all(W(Fr(j, Q_)) >= W(Fr(j + 1, Q_)) for j in range(0, SPAN + 3))
          and W(H_) == 0 and W(Fr(SPAN - 1, Q_)) > 0)
    check("narrow tent contributes exactly beta*q on the diagonal and 0 at other nodes",
          BETA * Q_ * max(Fr(0), 1 - Fr(0) * Q_) == BETA * Q_
          and all(BETA * Q_ * max(Fr(0), 1 - Fr(d, Q_) * Q_) == 0 for d in range(1, 5)))
    # broad tent at nodes is proportional to the overlap of integer windows of length 168
    ok = all((1 - BETA) / H_ * max(Fr(0), 1 - Fr(d, Q_) / H_)
             == (1 - BETA) / (H_ * SPAN) * len(set(range(0, SPAN)) & set(range(d, d + SPAN)))
             for d in range(0, SPAN + 3))
    check("broad tent node values = const * |[0,168) cap [d,d+168)| (Gram matrix, so PSD)", ok)

    def z(y):
        return min(W(y), W(y) / 2 + C_)

    ok = all(z(Fr(2 * j + 1, 2 * Q_)) >= (z(Fr(j, Q_)) + z(Fr(j + 1, Q_))) / 2
             for j in range(-SPAN - 3, SPAN + 3))
    check("z=min(W,W/2+c) lies above its chord on every grid cell (midpoints)", ok)
    check("z <= W and z = W/2 + min(W/2,c)",
          all(z(Fr(j, Q_)) <= W(Fr(j, Q_)) and
              z(Fr(j, Q_)) == W(Fr(j, Q_)) / 2 + min(W(Fr(j, Q_)) / 2, C_)
              for j in range(0, SPAN + 2)))
    for R in (100, 135, 32):
        ok = all(psi(Fr(2 * j + 1, 2 * Q_), R) == (psi(Fr(j, Q_), R) + psi(Fr(j + 1, Q_), R)) / 2
                 for j in range(0, R * Q_))
        ok = ok and all(0 <= psi(Fr(j, Q_), R) <= 1 for j in range(0, R * Q_ + 1))
        check(f"R={R}: psi affine on every grid cell of [0,R], 0<=psi<=1, "
              f"endpoint supports disjoint and gap R-9 > 2H", ok and R - 9 > 2 * H_)
    check("profile nonincreasing on [0,9/2]",
          all(a >= b for a, b in zip(HEIGHTS, HEIGHTS[1:])) and HEIGHTS[-1] == 0)
    # common rounding: for exact rational positions, the rounded index difference
    # takes floor/ceil of the scaled difference with interpolation probabilities
    den = 5
    ok = True
    for x in range(0, 17):
        for y in range(0, 17):
            # positions x/den, y/den in grid units; V uniform on [0,1): piecewise
            # constant on intervals [r/den,(r+1)/den)
            dist = {}
            for r in range(den):
                d = abs((x + r) // den - (y + r) // den)
                dist[d] = dist.get(d, 0) + Fr(1, den)
            diff = Fr(abs(x - y), den)
            lo = int(diff)
            f = diff - lo
            exp = {lo: 1 - f}
            if f:
                exp[lo + 1] = f
            ok = ok and dist == exp
    check("common rounding gives floor/ceil of the scaled difference with linear weights", ok)


# ---------------------------------------------------------------- grid tables
class Tables:
    def __init__(self, R, s=S_, c=C_):
        self.R, self.s, self.c = R, s, c
        n = self.n = R * Q_ + 1
        Wn = [W(Fr(d, Q_)) for d in range(n)]
        self.Wn = Wn
        # integer forms
        self.DW = lcm(*(w.denominator for w in Wn))
        self.Wi = [int(w * self.DW) for w in Wn]
        assert all(Fr(a, self.DW) == b for a, b in zip(self.Wi, Wn))
        Z = [s * min(w, w / 2 + c) for w in Wn]
        self.DZ = lcm(self.DW, *(v.denominator for v in Z))
        self.Zi = [int(v * self.DZ) for v in Z]
        assert all(Fr(a, self.DZ) == b for a, b in zip(self.Zi, Z))
        V = [min(c, Wn[max(0, d - 1)] / 2) for d in range(n)]
        self.DV = lcm(*(v.denominator for v in V))
        self.Vi = [int(v * self.DV) for v in V]
        assert all(Fr(a, self.DV) == b for a, b in zip(self.Vi, V))
        assert all(v == 0 for v in self.Vi[SPAN + 1:]) and self.Vi[SPAN] > 0
        # envelope e_r = profile at node max(0, r-2), r >= 0; zero for r < 0
        env = []
        r = 0
        while True:
            val = profile(Fr(max(0, r - 2), Q_))
            if val == 0:
                break
            env.append(val)
            r += 1
        self.env = env
        self.DE = lcm(*(v.denominator for v in env))
        self.ei = [int(v * self.DE) for v in env]
        self.ei_rev = self.ei[::-1]
        self.E = len(env)
        self.norm_loss = s * s * c * c * sum(v * v for v in env) / (BETA * Q_)
        self.psi = [psi(Fr(i, Q_), R) for i in range(n)]
        # tent for the windowed sum: Wi[d] = slope*(SPAN-d)_+ + diag*[d=0]
        self.slope = self.Wi[SPAN - 1]
        self.diag = self.Wi[0] - self.slope * SPAN
        assert all(self.Wi[d] == self.slope * max(0, SPAN - d) + (self.diag if d == 0 else 0)
                   for d in range(n))
        assert Fr(self.diag, self.DW) == BETA * Q_
        self.tent = np.array([SPAN - abs(d) for d in range(-SPAN + 1, SPAN)], dtype=np.int64)
        # float objects for the proposal
        Wf = np.array([float(w) for w in Wn])
        idx = np.abs(np.arange(n)[:, None] - np.arange(n)[None, :])
        G = Wf[idx]
        self.min_eig = None
        if n <= 800:
            self.min_eig = float(np.linalg.eigvalsh(G)[0])
        self.Ginv = np.linalg.inv(G)
        del G, idx
        self.o = self.Ginv @ np.ones(n)
        self.so = float(self.o.sum())
        self.Zf = np.array([float(v) for v in Z])

    # ---- floating proposal: min u'Gu + 2 Z'u, u >= 0, mass R-1 (active set)
    def propose(self, i):
        n = self.n
        lo, hi = max(0, i - SPAN), min(n, i + SPAN + 1)
        zwin = self.Zf[np.abs(np.arange(lo, hi) - i)]
        w = self.Ginv[:, lo:hi] @ zwin
        sw = float(w.sum())
        mass = self.R - 1
        Tset = np.array([], dtype=int)
        a = None
        for _ in range(25):
            if Tset.size == 0:
                level = (mass + sw) / self.so
                a = level * self.o - w
            else:
                k = Tset.size
                Msys = np.empty((k + 1, k + 1))
                Msys[:k, :k] = self.Ginv[np.ix_(Tset, Tset)]
                Msys[:k, k] = self.o[Tset]
                Msys[k, :k] = self.o[Tset]
                Msys[k, k] = self.so
                rhs = np.empty(k + 1)
                rhs[:k] = w[Tset]
                rhs[k] = mass + sw
                sol = np.linalg.solve(Msys, rhs)
                a = sol[k] * self.o - w + self.Ginv[:, Tset] @ sol[:k]
                a[Tset] = 0.0
            neg = np.flatnonzero(a < -1e-9)
            if neg.size == 0:
                break
            Tset = np.union1d(Tset, neg)
        return [int(v) for v in np.rint(a * SCALE)]

    # ---- exact pieces
    def Ga_scaled(self, a):
        """DW*SCALE*(Ga)_j as Python ints, by a direct windowed sum."""
        amax = max(abs(v) for v in a)
        assert amax * SPAN * SPAN < 2**62          # no int64 overflow possible
        conv = np.convolve(np.array(a, dtype=np.int64), self.tent)[SPAN - 1:SPAN - 1 + self.n]
        return [self.slope * int(t) + self.diag * v for t, v in zip(conv.tolist(), a)]

    def Ga_scaled_slow(self, a):
        n = self.n
        out = []
        for j in range(n):
            acc = 0
            for k in range(max(0, j - SPAN + 1), min(n, j + SPAN)):
                acc += self.Wi[abs(j - k)] * a[k]
            out.append(acc)
        return out

    def overlap(self, a, i):
        """max over all translates k and both orientations of
        sum_j a_j^+ V_ij e_{+-(j-k)}, times SCALE*DV*DE (an integer)."""
        n, E = self.n, self.E
        jlo, jhi = max(0, i - SPAN), min(n - 1, i + SPAN)
        p = [max(0, a[j]) * self.Vi[abs(j - i)] for j in range(jlo, jhi + 1)]
        Lw = len(p)
        best = 0
        e, er = self.ei, self.ei_rev
        # rightward piece: e index j-k in [0,E); with jj=j-jlo, kk=k-jlo in [-(E-1), Lw-1]
        for kk in range(-(E - 1), Lw):
            a0 = max(0, kk)
            a1 = min(Lw, kk + E)
            v = sum(map(mul, p[a0:a1], e[a0 - kk:a1 - kk]))
            if v > best:
                best = v
        # leftward piece: e index k-j in [0,E); kk in [0, Lw-1+E-1]
        # j runs from kk-(E-1) to kk; reversed envelope index (j-(kk-(E-1)))
        for kk in range(0, Lw + E - 1):
            base = kk - (E - 1)
            a0 = max(0, base)
            a1 = min(Lw, kk + 1)
            v = sum(map(mul, p[a0:a1], er[a0 - base:a1 - base]))
            if v > best:
                best = v
        return best

    def overlap_slow(self, a, i):
        n, E = self.n, self.E
        best = 0
        for k in range(-E - 2, n + E + 2):
            for sign in (1, -1):
                acc = 0
                for j in range(max(0, i - SPAN - 2), min(n, i + SPAN + 3)):
                    r = sign * (j - k)
                    if 0 <= r < E:
                        acc += max(0, a[j]) * self.Vi[abs(j - i)] * self.ei[r]
                best = max(best, acc)
        return best

    def margin(self, a, i, use_psi=True, slow=False):
        R, s, c = self.R, self.s, self.c
        ga = self.Ga_scaled_slow(a) if slow else self.Ga_scaled(a)
        # level l = min_j (Z_j + (Ga)_j)
        fz = self.DZ // self.DW
        lev = min(self.Zi[abs(j - i)] * SCALE + fz * g for j, g in enumerate(ga))
        level = Fr(lev, self.DZ * SCALE)
        if level <= 0:
            return None, level
        energy = Fr(sum(map(mul, a, ga)), self.DW * SCALE * SCALE)
        ov = self.overlap_slow(a, i) if slow else self.overlap(a, i)
        ov = Fr(ov, SCALE * self.DV * self.DE)
        bonus = 2 * c * s * s * self.psi[i] if use_psi else 0
        A = R - 1 - MASS_ERR
        m = (2 * A * level - energy - 2 * s * ov - self.norm_loss + bonus
             - R - 2 * c * s * s - COUNT_ERR)
        return m, level


def fmt(x):
    return f"{float(x):.6f}"


def certify_row(R):
    say(f"== section 4 grid certificate, R={R} ==")
    t0 = time.time()
    tb = Tables(R)
    n = tb.n
    say(f"   nodes {n}, envelope length {tb.E} (e_0..e_{tb.E-1}), "
        f"first entries {[str(v) for v in tb.env[:5]]}, sum e^2 = {fmt(sum(v*v for v in tb.env))}, "
        f"norm loss = {fmt(tb.norm_loss)}, W(0) = {tb.Wn[0]} ; setup {time.time()-t0:.1f}s")
    if tb.min_eig is not None:
        check(f"R={R}: float min eigenvalue of G >= beta*q - 1e-9",
              tb.min_eig >= float(BETA * Q_) - 1e-9, f"min eig {tb.min_eig:.9f}, beta*q {float(BETA*Q_)}")
    margins = [None] * n
    bad = []
    for i in range(n):
        a = tb.propose(i)
        m, level = tb.margin(a, i)
        margins[i] = m
        if m is None or m <= 0:
            bad.append(i)
        if i in (0, 12, n // 2):
            # cross-check the fast exact routines against the slow direct definitions
            assert tb.Ga_scaled(a) == tb.Ga_scaled_slow(a)
            assert tb.overlap(a, i) == tb.overlap_slow(a, i)
            say(f"   node {i}: level {fmt(level)}, margin {fmt(m)}, "
                f"negative charges {sum(1 for v in a if v < 0)}, slow/fast routines agree")
        if i % 400 == 0:
            say(f"   ... node {i}/{n-1}, {time.time()-t0:.0f}s")
    ok = not bad
    worst = min(range(n), key=lambda j: (margins[j] if margins[j] is not None else -10**9))
    half = (n - 1) // 2 + 1
    worst_half = min(range(half), key=lambda j: (margins[j] if margins[j] is not None else -10**9))
    check(f"R={R}: all {n} nodes have level>0 and positive margin", ok,
          f"failing nodes: {bad[:10]}" if bad else "")
    wm = margins[worst]
    say(f"   R={R}: centers checked {n} (half-range count {half}); least margin {fmt(wm)} "
        f"(floor {int(wm*1000//1)}/1000) at node {worst}; least over half range at node {worst_half} "
        f"= {fmt(margins[worst_half])}")
    asym = max(abs(margins[i] - margins[n - 1 - i]) for i in range(n) if margins[i] is not None
               and margins[n - 1 - i] is not None)
    say(f"   R={R}: max |margin(i) - margin(Rq-i)| = {float(asym):.3e} (reflection symmetry of the "
        f"certificate up to independent rounding of the charges)")
    claim = Fr(4 if R == 32 else 5, 1000)
    check(f"R={R}: least margin > {claim} as NOTES states, attained at node 12 or its mirror",
          wm > claim and worst in (12, n - 1 - 12), f"node {worst}")
    say(f"   row time {time.time()-t0:.0f}s")
    return tb, margins


def negative_controls():
    say("== negative controls (R=32, nodes 0..384) ==")
    R = 32
    half = range(0, R * Q_ // 2 + 1)

    def worst(tb, use_psi=True, shift=0, nodes=half):
        w = None
        for i in nodes:
            a = tb.propose(min(tb.n - 1, i + shift))
            m, level = tb.margin(a, i, use_psi=use_psi)
            val = m if m is not None else Fr(-10**6)
            if w is None or val < w[0]:
                w = (val, i)
        return w

    tb = Tables(R)
    w = worst(tb, use_psi=False)
    check("control A: dropping the endpoint bonus 2cs^2 psi makes the certificate fail",
          w[0] <= 0, f"least margin {fmt(w[0])} at node {w[1]}")
    w = worst(tb, shift=3, nodes=range(40, 60))
    check("control B: charges proposed for center i+3 fail at center i",
          w[0] <= 0, f"least margin {fmt(w[0])} at node {w[1]}")
    # The margin increases with s near the chosen value (a larger exceptional
    # set is easier to exclude), so the meaningful control lowers s.
    results = {}
    for s_alt in (Fr(99, 10), Fr(97, 10), Fr(96, 10), Fr(9)):
        tb2 = Tables(R, s=s_alt)
        w = worst(tb2)
        results[s_alt] = w[0]
        say(f"   info: s={float(s_alt)} (other parameters unchanged): least margin {fmt(w[0])} "
            f"at node {w[1]} -> {'FAILS' if w[0] <= 0 else 'passes'}")
    check("control C: the certificate fails at s=9.6 and s=9 (s=9.749 is close to the least "
          "value this kernel certifies)", results[Fr(96, 10)] <= 0 and results[Fr(9)] <= 0)


# ---------------------------------------------------------------- sections 1-3
def arithmetic_23():
    say("== sections 1-3 arithmetic at m >= 2^240 (exact fractions) ==")
    P = 240
    m = Fr(2**P)
    # L = ceil(m^(1/8)) <= m^(1/8) + 1 = m^(1/8)(1 + 2^-30) at m = 2^240, smaller ratio for larger m
    check("L=ceil(m^(1/8)) <= (101/100) m^(1/8) for m >= 2^240", 1 + Fr(1, 2**30) <= Fr(101, 100))
    check("n(L^3/4 + 2L^2) <= n L^3 needs L >= 8/3; L >= 2^30", Fr(1, 4) + Fr(2, 2**30) <= 1)
    check("rho = 32/L < 1 and m^(1/8) > 32 (monotonicity of (1+log(v/32))/v)", 2**30 > 32)
    for (Rs, A0, bstar, h0, D0) in (((100, 135), 2, Fr(1, 10), 12, 49), ((32,), 5, Fr(1, 3), 18, 183)):
        tag = f"R in {Rs}"
        # e <= n L / 2 <= A0 m (101/100) m^(1/8) / 2
        e_c = A0 * Fr(101, 200)                 # coefficient of m^(9/8)
        q4_c = A0 * Fr(101, 100)**3             # coefficient of m^(11/8)
        # divide the displayed sum by m^(15/8); use m >= 2^240 for negative powers
        total = (13 * e_c * Fr(1, 2**(3 * P // 4))        # 13 e   : m^(9/8-15/8) = m^(-3/4)
                 + 6 * Fr(1, 2**(3 * P // 8))             # 6 m^(3/2): m^(-3/8)
                 + 48 * q4_c * Fr(1, 2**(P // 2))         # 48 Q4  : m^(-1/2)
                 + 2 * bstar * Fr(1, 2**(7 * P // 8))     # 2 b    : m^(-7/8)
                 + 4 * h0 * e_c)                          # 4 H0 e : exponent 0
        check(f"{tag}: discard sum e+2m^1.5+24Q4+6e+2b+4m^1.5+24Q4+6e+4H0e < D0 m^(15/8)",
              total < D0, f"coefficient {float(total):.6f} < {D0}; leading term 4*h0*(101/200)*A0 = "
              f"{4*h0*e_c}")
        J = 3 * bstar * (1 + bstar)
        for R in Rs:
            tau = Fr(1, R)
            check(f"R={R}: set-aside J^2/h0^4 < eps*tau", J * J / h0**4 < EPS * tau,
                  f"{float(J*J/h0**4):.3e} < {float(EPS*tau):.3e}")
            check(f"R={R}: |B0| = ceil((s+eps) tau m) <= b* m", (S_ + EPS) * tau + 1 / m < bstar,
                  f"{float((S_+EPS)*tau):.5f} < {float(bstar):.5f}")
            check(f"R={R}: mass error 32 A0 R m^(-1/8) <= 1e-5", 32 * A0 * R * Fr(1, 2**(P // 8)) <= MASS_ERR,
                  f"{float(32*A0*R/2**30):.3e}")
            W0 = W(0)
            berr = R / m            # s' - s <= R/m
            err = R * R * W0 * (1 / m + 2 * D0 * Fr(1, 2**(P // 8))) + 2 * C_ * berr * (2 * S_ + berr)
            check(f"R={R}: R^2 W(0)(1/m + 2 D0 m^(-1/8)) + 2c(s'^2-s^2) <= 14/1000", err <= COUNT_ERR,
                  f"{float(err):.6f}")
            check(f"R={R}: s+eps-1+R/m < 35/4", S_ + EPS - 1 + R / m < Fr(35, 4),
                  f"{float(S_+EPS-1):.4f}")
            check(f"R={R}: host condition m >= 1e14 R^2", m >= 10**14 * R * R)
            check(f"R={R}: k-|F| > 0, i.e. 1-tau > 32 A0 m^(-1/8)", 1 - tau > 32 * A0 * Fr(1, 2**30))
        if 32 in Rs:
            check("R=32: initial container (1+124/32) < 5 = A0", 1 + Fr(124, 32) < A0)
        else:
            check("R=100,135: initial container 1+K tau < 2 = A0 (K=37.5, 35.9)",
                  1 + Fr(375, 10) / 100 < 2 and 1 + Fr(359, 10) / 135 < 2)


# ---------------------------------------------------------------- section 5
def deletion_table():
    say("== section 5 table ==")
    import mpmath as mp
    mp.mp.dps = 60
    K = Fr(35, 4)
    eta = Fr(1, 10**9)
    log2_hi = Fr(7, 10)
    check("log 2 < 7/10 via cubic Taylor of exp(7/10) > 2",
          1 + log2_hi + log2_hi**2 / 2 + log2_hi**3 / 6 > 2 and mp.log(2) < mp.mpf(7) / 10)
    rows = [
        (100, 240, Fr(106, 100000), Fr(1055, 10**6), 254, 2),
        (135, 240, Fr(106, 100000), Fr(1055, 10**6), 347, 2),
        (100, 360, Fr(74, 10**7), Fr(73, 10**7), 221, 2),
        (135, 360, Fr(74, 10**7), Fr(73, 10**7), 290, 2),
        (32, 240, Fr(17, 10000), Fr(167, 100000), 118, 5),
        (32, 360, Fr(13, 10**6), Fr(12, 10**6), 103, 5),
    ]
    for R, P, g, z0, dclaim, A0 in rows:
        tag = f"R={R}, N>=2^{2*P}"
        tau = Fr(1, R)
        delta = (tau + g) / (1 - K * tau)
        u = 1 - delta - eta
        m0 = 2**P
        check(f"{tag}: 0<delta<1/2<u<1", 0 < delta < Fr(1, 2) < u < 1, f"delta={float(delta):.8f}")
        check(f"{tag}: (1-2delta)+delta(1+K tau) = 1-tau-g and 1+K tau < 2",
              (1 - 2 * delta) + delta * (1 + K * tau) == 1 - tau - g and 1 + K * tau < 2)
        check(f"{tag}: m0 >= 1e14 R^2 and m0 >= 2^240 (range of Theorem 1) and m0 >= 81",
              m0 >= 10**14 * R * R and m0 >= 2**240)
        # note's rational shortcuts (all powers of m0 exact because 24 | P)
        assert P % 24 == 0
        check(f"{tag}: shortcut inputs (3240000R)^(1/3)<1000, (2 log m0)^(4/3)<10000",
              3240000 * R < 10**9 and 2 * P * log2_hi < 1000)
        first = Fr(2 * 1000 * 10000, 2**(P // 3)) + 2 * P * log2_hi / m0
        refine = Fr(32 * A0, 2**(P // 8)) * (1 + (Fr(P, 8) - 5) * log2_hi)
        dele = 96 * P * log2_hi / 2**(P // 4)
        e_m = Fr(52, 2**(P // 8)) + Fr(64, 2**(P // 4))
        check(f"{tag}: e_m + z0 < g (exact at m0)", e_m + z0 < g,
              f"e_m={float(e_m):.3e}, g-z0={float(g-z0):.3e}")
        check(f"{tag}: B_m + P_m/m < z0^2 - 1e-14 (note's rational upper bounds at m0)",
              first + refine + dele < z0 * z0 - Fr(1, 10**14),
              f"lhs={float(first+refine+dele):.6e}, rhs={float(z0*z0-Fr(1,10**14)):.6e}")
        # independent 60-digit evaluation of the displayed expressions at m0 and beyond
        ok = True
        prev = None
        for extra in (0, 1, 8, 64, 1000):
            m = mp.mpf(2)**(P + extra)
            lm = mp.log(m)
            Bm = (2 * mp.cbrt(3240000 * R) * (2 * lm)**(mp.mpf(4) / 3) * m**(-mp.mpf(1) / 3)
                  + 2 * lm / m + 32 * A0 * m**(-mp.mpf(1) / 8) * (1 + lm / 8 - mp.log(32)))
            Pm_over_m = 96 * m**(-mp.mpf(1) / 4) * lm
            em = 52 * m**(-mp.mpf(1) / 8) + 64 * m**(-mp.mpf(1) / 4)
            val = Bm + Pm_over_m
            rhs = mp.mpf(z0.numerator) / z0.denominator
            ok = ok and val < rhs * rhs - mp.mpf(10)**-14 and em + rhs < mp.mpf(g.numerator) / g.denominator
            if prev is not None:
                ok = ok and val < prev[0] and em < prev[1]
            prev = (val, em)
            if extra == 0:
                detail = (f"mpmath at m0: B_m+P_m/m={mp.nstr(val, 8)}, z0^2-1e-14="
                          f"{mp.nstr(rhs*rhs-mp.mpf(10)**-14, 8)}, e_m+z0={mp.nstr(em+rhs, 10)}, g={float(g)}")
        check(f"{tag}: same two comparisons by 60-digit evaluation at m0 and at 2^1, 2^8, 2^64, "
              f"2^1000 times m0 (values decrease)", ok, detail)
        check(f"{tag}: monotonicity conditions log m0 > 4 (terms m^-a log^d m, d/a <= 4) "
              f"and m0^(1/8) > 32", Fr(P, 2) > 4 and 2**(P // 8) > 32,
              "log m0 >= P/2 from log 2 >= 1/2")
        # probabilities
        N0 = 2**(2 * P)
        check(f"{tag}: N >= 2^{2*P} gives m >= m0 (M=floor(N/u) >= N since u<1) and M <= 2N (u>=1/2)",
              u < 1 and u >= Fr(1, 2))
        check(f"{tag}: mean (1-delta)M > N + eta N - 1 since (1-delta)/u = 1+eta/u > 1+eta; "
              f"variance delta M <= N", (1 - delta) / u > 1 + eta and 2 * delta <= 1)
        check(f"{tag}: eta N >= 2 and 4/(eta^2 N) < 1/4", eta * N0 >= 2 and 4 / (eta**2 * N0) < Fr(1, 4))
        # exp(-1e-14 m) < 1/4  <=  1e-14 m > 2 > log 4
        check(f"{tag}: exp(-1e-14 m) < 1/4", Fr(m0, 10**14) > 2)
        d = 2
        while not (1 - tau)**2 < (1 - Fr(1, d))**2 * u:
            d += 1
        check(f"{tag}: least d with (1-tau)^2 < (1-1/d)^2 u is {d}; NOTES claims {dclaim}", d == dclaim,
              f"margin at d: {float((1-Fr(1,d))**2*u-(1-tau)**2):.3e}")
    tau = Fr(1, 32)
    lim = tau / (1 - K * tau)
    check("limit: delta -> 4/93 and (1-tau)^2/(1-delta) = (31/32)^2 * 93/89",
          lim == Fr(4, 93) and (1 - tau)**2 / (1 - lim) == Fr(31, 32)**2 * Fr(93, 89),
          f"coefficient {float(mp.mpf(31)/32*mp.sqrt(mp.mpf(93)/89)):.8f}")


if __name__ == "__main__":
    which = sys.argv[1:] or ["struct", "arith", "deletion", "32", "control", "100", "135"]
    if "struct" in which:
        structural_checks()
    if "arith" in which:
        arithmetic_23()
    if "deletion" in which:
        deletion_table()
    total = 0
    for key in which:
        if key in ("32", "100", "135"):
            tb, margins = certify_row(int(key))
            total += tb.n
            del tb
        if key == "control":
            negative_controls()
    say(f"total centers certified: {total}")
    say(f"runtime {time.time()-T0:.0f}s")
    if FAILS:
        say("FAILED CHECKS: " + "; ".join(FAILS))
        sys.exit(1)
    say("ALL CHECKS PASSED")
