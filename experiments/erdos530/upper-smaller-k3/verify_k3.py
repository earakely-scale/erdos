"""Independent replay of upper-smaller-k3 (t-ab6c51e5af), written for t-2c17c79ecc.

Does not import check.py. Python 3.10+, NumPy. Floating point only proposes charges;
every certified bound is exact integer/Fraction arithmetic.

  OPENBLAS_NUM_THREADS=1 python3 -B verify_k3.py [--samples32 N] [--samples100 N] [--seed S]

Part A: kernel (1) and its grid matrix (PSD by construction), W(0), unit integral.
Part B: per (i,l) pair, the exact bound (6) for the decoded height table P_l, on a
        sample of pairs (all small overlaps, all full overlaps, plus random pairs).
Part C: the scalar constants of sections 1, 4 and 5 recomputed exactly.
"""
import argparse
import json
import random
import time
from fractions import Fraction as F
from math import ceil, floor, log, sqrt
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
Qm = 16                                   # mesh Q
TENTS = {1: 4, 2: 2, 3: 7, 4: 10, 5: 5, 6: 37, 7: 10}   # percent, plus 1/4 at width 1/16
S = F(6997, 1000)
EPS = F(1, 1250)
HEIGHT = 2**14
CHARGE = 2**22
BAND_STARTS = (0, 12, 24, 40, 56, 80)


# ---------------------------------------------------------------- Part A
def tent(h, x):
    """T_h(x) = (1-|x|/h)_+/h, exact."""
    x = abs(x)
    return max(F(0), 1 - x / h) / h


def W(x):
    return F(1, 4) * tent(F(1, 16), x) + sum(F(c, 100) * tent(F(h), x) for h, c in TENTS.items())


def kernel():
    w = [W(F(d, Qm)) for d in range(0, 7 * Qm + 2)]
    assert w[-1] == 0 and w[-2] == 0, "support |d| < 112"
    assert w[0] == F(2929, 700), w[0]
    # unit integral: 1/4 + sum c/100 (each T_h has integral 1)
    assert F(1, 4) + sum(F(c, 100) for c in TENTS.values()) == 1
    # Riemann sum on the mesh equals the integral (piecewise linear, knots on the mesh)
    assert (2 * sum(w) - w[0]) / Qm == 1
    # PSD decomposition: Q*w_d = Q/4*[d=0]*Q... check w_d = 4[d=0] + sum c/100 (Qh-|d|)_+/(Q h^2)
    for d, wd in enumerate(w):
        dec = (4 if d == 0 else 0) + sum(F(c, 100) * max(0, Qm * h - d) / (Qm * h * h) for h, c in TENTS.items())
        assert dec == wd
    # monotone decreasing in |d| (W even decreasing)
    assert all(w[k] >= w[k + 1] for k in range(len(w) - 1))
    return w


# ---------------------------------------------------------------- tables
def band(d):
    b = max(k for k, s in enumerate(BAND_STARTS) if abs(d) >= s)
    return 2 * b + (1 if d > 0 else 0)


def interp(knots, ys, x):
    """floor of the linear interpolant of integer numerators."""
    assert knots[0] == 0
    if x >= knots[-1]:
        return ys[-1]
    k = max(t for t in range(len(knots)) if knots[t] <= x)
    x0, x1, y0, y1 = knots[k], knots[k + 1], ys[k], ys[k + 1]
    return y0 + ((y1 - y0) * (x - x0)) // (x1 - x0)   # Python // is floor


class Table:
    def __init__(self, entries, n):
        self.entries = entries
        assert entries[0]["lo"] == 0 and entries[-1]["hi"] == n
        for a, b in zip(entries, entries[1:]):
            assert b["lo"] == a["hi"] + 1
        for e in entries:
            hs = e["heights"]
            assert len(hs) == 12 and all(0 <= y <= HEIGHT for row in hs for y in row)
            if "rad" in e:
                r = e["rad"]
                assert r % 8 == 0 and e["lo"] >= 2 * r
                assert all(len(row) == 2 * (r // 8) + 1 for row in hs)
            else:
                assert e["knots"][-1] == e["hi"] and all(len(row) == len(e["knots"]) for row in hs)

    def entry(self, l):
        for e in self.entries:
            if e["lo"] <= l <= e["hi"]:
                return e
        raise KeyError(l)

    def P(self, l, i, d):
        """Height numerator P_l(i,d) * 2^14, for 0 <= i <= l, from the published description."""
        assert 0 <= i <= l
        e = self.entry(l)
        row = e["heights"][band(d)]
        if "rad" not in e:
            return interp(e["knots"], row, i)
        r = e["rad"]
        nk = r // 8
        knots = list(range(0, r + 1, 8))
        first = row[:nk] + [row[-1]]
        second = row[nk:]           # second profile before its last knot, then the common ordinate
        assert len(second) == nk + 1
        if i < r:
            return interp(knots, first, i)
        if l - i < r:
            return interp(knots, second, l - i)
        return row[-1]


def H_num(tab, l, i, j):
    """2*HEIGHT * H_l(i,j), formula (5); exterior nodes j > l get full credit."""
    if j > l:
        return 2 * HEIGHT
    d = j - i
    return HEIGHT + tab.P(l, i, d) - tab.P(l, l - j, d)


# ---------------------------------------------------------------- Part B
def certify(R, tab, w, Gf, Gint, DEN, pairs, log):
    n = Qm * R
    A = F(R - 1) - F(1, 100000)
    target = R + F(1, 250)
    worst = None
    wnum = [int(x * DEN) for x in w]          # exact: DEN chosen so all w_d*DEN are integers
    assert all(F(a, DEN) == b for a, b in zip(wnum, w))
    for k, (i, l) in enumerate(pairs):
        if k % 100 == 0:
            log(f"  R={R}: pair {k}/{len(pairs)} (i,l)=({i},{l})")
        # exact Z_j = s * w_{j-i} * H_l(i,j)  as Fraction
        Hn = [H_num(tab, l, i, j) for j in range(n + 1)]
        assert all(0 <= h <= 2 * HEIGHT for h in Hn)
        Z = [S * F(wnum[abs(j - i)] if abs(j - i) < len(wnum) else 0, DEN) * F(Hn[j], 2 * HEIGHT)
             for j in range(n + 1)]
        Zf = np.array([float(z) for z in Z])
        # propose: projected gradient on {u >= 0, sum u = A}; f = u'Gu + 2Z'u (strongly convex, mu >= 8)
        Af = float(A)
        u = np.full(n + 1, Af / (n + 1))
        step = 1.0 / (2 * 16.0)
        for _ in range(150):   # contraction factor <= 3/4 per step (mu >= 8, L <= 32)
            g = 2 * (Gf @ u + Zf)
            u = proj_simplex(u - step * g, Af)
        c = np.floor(u * CHARGE).astype(np.int64)
        assert c.min() >= 0 and int(c.max()) * int(Gint.sum(axis=1).max()) < 2**62
        Gc = Gint @ c                                  # exact int64 (bound asserted above)
        # lambda = min_j (Gc)_j/(DEN*2^22) + Z_j, exact
        lam = min(F(int(Gc[j]), DEN * CHARGE) + Z[j] for j in range(n + 1))
        cGc = F(sum(int(a) * int(b) for a, b in zip(c.tolist(), Gc.tolist())), DEN * CHARGE * CHARGE)
        bound = 2 * A * lam - cGc
        ok = lam > 0 and bound > target
        exc = bound - R
        if worst is None or exc < worst[0]:
            worst = (exc, i, l)
        if not ok:
            log(f"  FAIL R={R} i={i} l={l}: bound-R = {float(exc):.6f}")
    return worst


def band_array():
    d = np.arange(-7 * Qm - 1, 7 * Qm + 2)
    return np.array([band(int(x)) for x in d]), 7 * Qm + 1


def certify_all_i(R, tab, w, Gf, Gint, DEN, l, U0=None, iters=120):
    """Exact bound (6) for every 0 <= i <= l at one overlap l, batched.
    Returns (min excess as Fraction, argmin i, failures, U)."""
    n = Qm * R
    A = F(R - 1) - F(1, 100000)
    BA, off = band_array()
    # decode P_l[band, i] using a representative displacement of each signed band
    reps = []
    for b in range(12):
        start = BAND_STARTS[b // 2]
        reps.append(start if b % 2 else -start)   # b even: d <= 0 rows; b odd: d > 0
    reps[1] = 1                                    # band 0, d > 0 starts at d = 1
    for b in range(12):
        assert band(reps[b]) == b
    P = np.array([[tab.P(l, i, reps[b]) for i in range(l + 1)] for b in range(12)], dtype=np.int64)
    I = np.arange(l + 1)[:, None]
    J = np.arange(n + 1)[None, :]
    D = J - I
    inner = np.abs(D) <= 7 * Qm
    B = BA[np.clip(D, -7 * Qm - 1, 7 * Qm + 1) + off]
    own = P[B, np.broadcast_to(I, D.shape)]
    partner = P[B, np.broadcast_to(np.clip(l - J, 0, l), D.shape)]
    Hn = np.where(J > l, 2 * HEIGHT, HEIGHT + own - partner)
    wint = np.zeros(7 * Qm + 2, dtype=np.int64)
    for d in range(7 * Qm + 2):
        wint[d] = int(w[d] * DEN)
    Wd = np.where(inner, wint[np.minimum(np.abs(D), 7 * Qm + 1)], 0)
    Zf = (float(S) * Wd / DEN * Hn / (2 * HEIGHT)).T          # (n+1) x (l+1)
    Af = float(A)
    U = np.full((n + 1, l + 1), Af / (n + 1)) if U0 is None else U0
    step = 1.0 / 32.0
    Y, Uprev, tk = U.copy(), U.copy(), 1.0
    for _ in range(iters):                                      # FISTA on the scaled simplex
        Un = proj_simplex_cols(Y - step * 2 * (Gf @ Y + Zf), Af)
        tn = (1 + sqrt(1 + 4 * tk * tk)) / 2
        Y = Un + ((tk - 1) / tn) * (Un - Uprev)
        Uprev, tk = Un, tn
    U = Uprev
    C = np.floor(U * CHARGE).astype(np.int64)
    assert C.min() >= 0 and C.max() < 2**28
    # exact G C via two float products, each exact (< 2^53): C = C1*2^11 + C0
    C1, C0 = C >> 11, C & 2047
    G1 = Gint.astype(float)
    assert np.all(G1.astype(np.int64) == Gint) and Gint.max() < 2**53
    P1, P0 = G1 @ C1.astype(float), G1 @ C0.astype(float)
    assert P1.max() < 2**52 and P0.max() < 2**52
    GC = P1.astype(np.int64) * 2048 + P0.astype(np.int64)
    # Z lower bound in units 1/(DEN 2^22): floor(6997/1000 * wint * Hn * 2^22 / 2^15)
    X = (Wd * Hn).T
    assert X.max() * 111952 < 2**63
    Zlow = (X * 111952) // 125
    lamnum = (GC + Zlow).min(axis=0)                            # lower bound on lambda * DEN 2^22
    Co, GCo = C.astype(object), GC.astype(object)
    cGc = (Co * GCo).sum(axis=0)
    worst, wi, fails = None, None, []
    unit = DEN * CHARGE
    for i in range(l + 1):
        lam = F(int(lamnum[i]), unit)
        bound = 2 * A * lam - F(int(cGc[i]), unit * CHARGE)
        if not (lam > 0 and bound > R + F(1, 250)):
            fails.append(i)
        if worst is None or bound - R < worst:
            worst, wi = bound - R, i
    return worst, wi, fails, U


def proj_simplex_cols(V, a):
    Us = -np.sort(-V, axis=0)
    css = np.cumsum(Us, axis=0) - a
    ind = np.arange(1, V.shape[0] + 1)[:, None]
    cond = Us - css / ind > 0
    rho = V.shape[0] - np.argmax(cond[::-1], axis=0)          # last True index + 1
    theta = css[rho - 1, np.arange(V.shape[1])] / rho
    return np.maximum(V - theta, 0)


def proj_simplex(v, a):
    """Euclidean projection onto {x >= 0, sum x = a}."""
    u = np.sort(v)[::-1]
    css = np.cumsum(u) - a
    ind = np.arange(1, len(v) + 1)
    cond = u - css / ind > 0
    rho = ind[cond][-1]
    theta = css[cond][-1] / rho
    return np.maximum(v - theta, 0)


def grid(R, w):
    n = Qm * R
    DEN = 100 * Qm * 176400        # 100*Q*lcm(1^2..7^2); checked exact in certify
    idx = np.arange(n + 1)
    D = np.abs(idx[:, None] - idx[None, :])
    wfull = np.zeros(n + 1, dtype=np.int64)
    for d in range(min(len(w), n + 1)):
        assert (w[d] * DEN).denominator == 1
        wfull[d] = int(w[d] * DEN)
    Gint = wfull[D]
    Gf = Gint.astype(float) / DEN
    return Gf, Gint, DEN


# ---------------------------------------------------------------- Part C
def constants(log, w):
    W0 = w[0]
    log(f"W(0) = {W0} = {float(W0):.9f}")
    # Theorem 1 width: s + eps - 1 (+ R/m, negligible at m >= 2^240) < 5.998
    k = S + EPS - 1
    log(f"s+eps-1 = {k} = {float(k)}; slack to 2999/500: {float(F(2999,500)-k):.3e} (R/m <= 100*2^-240)")
    assert k + F(100, 2**240) < F(2999, 500)
    for R, bstar, h0, D0, A0 in ((32, F(1, 3), 18, 183, 5), (100, F(1, 10), 12, 49, 2)):
        tau = F(1, R)
        setaside = (3 * bstar * (1 + bstar))**2 / h0**4
        log(f"R={R}: set-aside/m = {float(setaside):.3e} < eps*tau = {float(EPS*tau):.3e}: {setaside < EPS*tau}")
        assert setaside < EPS * tau
        start = (S + EPS) * tau
        log(f"R={R}: outsider fraction (s+eps)tau = {float(start):.5f} <= b* = {bstar}: {start <= bstar}")
        assert start <= bstar
        # mass A: (1-tau)m - |F| over tau m >= R - 1 - 32 A0 m^{-1/8} R; m = 2^240
        mloss = F(32 * A0 * R, 2**30)
        log(f"R={R}: record mass loss 32*A0*R*m^(-1/8) = {float(mloss):.3e} <= 1e-5: {mloss <= F(1,100000)}")
        assert mloss <= F(1, 100000)
        # error in (3): R^2 W(0) (1/m + 2 D0 m^{-1/8}), m = 2^240
        err = R * R * W0 * (F(1, 2**240) + 2 * D0 * F(1, 2**30))
        log(f"R={R}: error (3) = {float(err):.7f} < 1/250: {err < F(1,250)}")
        assert err < F(1, 250)
        # incidence lemma (upper-new-cover §2): e + 2m^1.5 + 24Q4 + 6e + 2b + 4m^1.5 + 24Q4 + 6e + 4H0 e < D0 m^(15/8)
        # with e <= (101/200) A0 m^(9/8), Q4 <= A0 (101/100)^3 m^(11/8), b <= b* m, H0 = h0 m^(3/4); divide by m^(15/8)
        mm = F(2)**240
        r8 = F(2)**30          # m^(1/8)
        e_ = F(101, 200) * A0 * mm * r8          # m^(9/8)
        Q4 = A0 * F(101, 100)**3 * mm * r8**3      # m^(11/8)
        m15 = mm * r8**4 * mm / mm * 1             # m^(3/2) = m * m^(1/2) = m * r8^4
        tot = 13 * e_ + 6 * m15 + 48 * Q4 + 2 * bstar * mm + 4 * h0 * (r8**6) * e_
        ratio = tot / (mm * r8**7)
        log(f"R={R}: discarded incidences / m^(15/8) <= {float(ratio):.4f} < D0 = {D0}: {ratio < D0}")
        assert ratio < D0
    # Section 5: H_b(q) = (1+b)q - (96/95) b q^2 = kappa at b = (s-1)/32
    kappa = F(31, 32)
    b = (S - 1) / 32
    # (96/95) b q^2 - (1+b) q + kappa = 0, clear denominators
    a2, a1, a0 = F(96, 95) * b, -(1 + b), kappa
    scale = 1 / a0 * 2945000
    log(f"b_inf = {b}; polynomial *{scale}: {a2*scale} q^2 + {a1*scale} q + {a0*scale}")
    assert (a2 * scale, a1 * scale, a0 * scale) == (575712, -3609715, 2945000)
    p = lambda q: 575712 * q * q - 3609715 * q + 2945000
    lo, hi = F(96409665161, 10**11), F(96409665162, 10**11)
    assert p(lo) > 0 > p(hi)
    # decreasing on [0,1]: derivative 2*575712 q - 3609715 < 0 for q <= 1
    assert 2 * 575712 - 3609715 < 0
    # coefficient 31/(32 sqrt q*) in (0.98662343, 0.98662345)
    c_lo, c_hi = F(98662343, 10**8), F(98662345, 10**8)
    assert (kappa / c_hi)**2 < lo and hi < (kappa / c_lo)**2
    disc = 3609715**2 - 4 * 575712 * 2945000
    qs = (3609715 - sqrt(disc)) / (2 * 575712)
    log(f"q* = {qs:.12f}; 31/(32 sqrt q*) = {31/(32*sqrt(qs)):.10f}")
    # H_0(q) = q + 95 q (1-q) lambda0 < kappa on the bracket
    l0 = F(4, 10**6)
    H0 = max(q + 95 * q * (1 - q) * l0 for q in (lo, hi))   # increasing in q there
    log(f"H_0 on bracket <= {float(H0):.10f} < kappa = {float(kappa)}: {H0 < kappa}")
    assert H0 < kappa
    # Theorem 2 constants
    gamma = F(986629, 10**6)
    q = (kappa / gamma)**2
    log(f"q = (kappa/gamma)^2 = {float(q):.12f}; gamma > limiting coefficient: {gamma > c_hi}; gamma < 74/75: {gamma < F(74,75)}")
    assert gamma < F(74, 75)
    # Finite threshold: M = floor(N/q) = 2^512 at N0 = ceil(q 2^512)
    N0 = -((-q.numerator * 2**512) // q.denominator)
    M = (N0 * q.denominator) // q.numerator
    log(f"N0 = ceil(q 2^512) gives M = floor(N0/q) = 2^512: {M == 2**512}; N0 <= 2^512: {N0 <= 2**512}")
    assert M == 2**512 and N0 <= 2**512
    # O3 and a: theta = 2 (beta h/(h^2 - 2 beta))^2, O3 = t + theta + xi, a = kappa + O3 + xi
    beta, h, xi, t = F(26, 100), 1000, F(1, 2**74), S / 32
    theta = 2 * (beta * h / (h * h - 2 * beta))**2
    O3 = t + theta + xi
    a = kappa + O3 + xi
    log(f"O3 = {float(O3):.9f}, a = {float(a):.10f} < 1.187406386: {a < F(1187406386, 10**9)}; O3 < beta: {O3 < beta}")
    assert a < F(1187406386, 10**9) and O3 < beta
    lam_star = (a - 1) / 95
    log(f"lambda* = (a-1)/95 = {float(lam_star):.6e} in (4e-6, 1e-2): {F(4,10**6) < lam_star < F(1,100)}")
    assert F(4, 10**6) < lam_star < F(1, 100)
    # excess in (3) at the finite threshold with D0 replaced by b_m: we only recheck the kernel-height ratio
    log(f"kernel height ratio vs K=7 kernel is taken from check.py's cost routine (not re-derived here)")
    return dict(q=q, a=a, lam_star=lam_star, kappa=kappa)


def rate_check(log, consts):
    """Recompute D at the two corners with high-precision logs (not certified intervals):
    a sanity replay of 'both lower rates exceed 1.4094e-9' given f = 64 m^(-5/32), x0 = 1 + 52 m^(-1/8)."""
    from decimal import Decimal, getcontext
    getcontext().prec = 60
    q = consts["q"]; a = consts["a"]; kappa = consts["kappa"]; lam_star = consts["lam_star"]
    m = Decimal(2) ** 256
    Dd = lambda fr: Decimal(fr.numerator) / Decimal(fr.denominator)
    qd = Dd(q); y = Decimal(10003) / Decimal(10000)
    Ay = 1 - qd + qd * y
    By = (1 - qd)**2 + (1 - (1 - qd)**2) * y
    f = 64 * m ** (Decimal(-5) / 32)
    x0 = 1 + 52 * m ** (Decimal(-1) / 8)
    e = Decimal(2) ** -256
    l0 = Decimal(4) / Decimal(10**6)
    out = []
    for x, u in ((1 - Dd(lam_star), Dd(a) + e), (x0, 1 + 95 * l0 + e)):
        D = (Dd(kappa) - f) * y.ln() - x * (Ay * Ay / By).ln() - u * (By / Ay).ln()
        out.append(D)
        log(f"corner x={float(x):.9f} u={float(u):.9f}: D = {float(D):.6e} > 1.4094e-9: {D > Decimal('1.4094e-9')}")
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--samples32", type=int, default=400)
    ap.add_argument("--samples100", type=int, default=60)
    ap.add_argument("--small32", type=int, default=24)
    ap.add_argument("--small100", type=int, default=12)
    ap.add_argument("--seed", type=int, default=20261204)
    ap.add_argument("--all-i", type=str, default="", help="R:l1,l2,... certify every i at these overlaps; 'R:stride:k' for every k-th l")
    args = ap.parse_args()

    def log(s):
        print(s, flush=True)

    w = kernel()
    if args.all_i:
        R, spec = args.all_i.split(":", 1)
        R = int(R); n = Qm * R
        if spec.startswith("stride:"):
            k = int(spec.split(":")[1]); ls = list(range(0, n + 1, k)) + [n]
        else:
            ls = [int(x) for x in spec.split(",")]
        tab = Table(json.loads((HERE / f"allocations-{R}.json").read_text()), n)
        Gf, Gint, DEN = grid(R, w)
        overall = None
        t0 = time.time()
        for l in sorted(set(ls)):
            exc, i, fails, _ = certify_all_i(R, tab, w, Gf, Gint, DEN, l)
            log(f"R={R} l={l}: all {l+1} i certified exactly: {not fails}; min excess {float(exc):.6f} at i={i}"
                + (f"; FAILS at {fails[:10]}" if fails else "") + f" [{time.time()-t0:.0f}s]")
            if overall is None or exc < overall[0]:
                overall = (exc, i, l)
        log(f"ALL-I R={R}: {len(set(ls))} overlaps; smallest certified excess {float(overall[0]):.6f} at (i,l)={overall[1:]}; > 1/250: {overall[0] > F(1,250)}")
        return
    log("Part A: kernel (1) exact checks passed (W(0)=2929/700, unit integral, mesh sum, PSD tent decomposition)")
    consts = constants(log, w)
    rate_check(log, consts)
    rng = random.Random(args.seed)
    for R, nsamp, small in ((32, args.samples32, args.small32), (100, args.samples100, args.small100)):
        if nsamp < 0:
            continue
        n = Qm * R
        tab = Table(json.loads((HERE / f"allocations-{R}.json").read_text()), n)
        Gf, Gint, DEN = grid(R, w)
        pairs = {(i, l) for l in range(small + 1) for i in range(l + 1)}
        pairs |= {(i, n) for i in range(0, n + 1, max(1, n // 64))} | {(0, n), (n, n), (n // 2, n)}
        # boundaries of every table entry, both ends of the overlap
        for e in tab.entries:
            for l in (e["lo"], e["hi"]):
                for i in (0, 1, l // 2, l - 1, l):
                    if 0 <= i <= l:
                        pairs.add((i, l))
                if "rad" in e:
                    r = e["rad"]
                    for i in (r - 1, r, l - r, l - r + 1):
                        if 0 <= i <= l:
                            pairs.add((i, l))
        extra = 0
        while extra < nsamp:
            l = rng.randint(0, n); i = rng.randint(0, l)
            if (i, l) not in pairs:
                pairs.add((i, l)); extra += 1
        pairs = sorted(pairs, key=lambda p: (p[1], p[0]))
        t0 = time.time()
        worst = certify(R, tab, w, Gf, Gint, DEN, pairs, log)
        log(f"Part B R={R}: {len(pairs)} pairs checked exactly in {time.time()-t0:.0f}s; "
            f"smallest certified excess bound-R = {float(worst[0]):.6f} at (i,l)={worst[1:]}; "
            f"needed > 1/250 = 0.004: {worst[0] > F(1,250)}")


if __name__ == "__main__":
    main()
