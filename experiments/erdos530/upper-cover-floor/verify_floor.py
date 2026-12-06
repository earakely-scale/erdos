"""Independent replay of upper-cover-floor (t-99996c7d56), written for t-522c36f166.

Written from NOTES.md alone; it does not import check.py (here or in upper-smaller-k3/).
Python 3.10+, NumPy (only for exact int64 window sums; every int64 bound is asserted).
Every certified inequality is exact integer / Fraction arithmetic.

  OPENBLAS_NUM_THREADS=1 python3 -B verify_floor.py [--part kernel,dual,primal,root] [--row 32|100]

Part A  kernel (1): w_d = W(d/16) exactly, integer weights, B = G - 4I is PSD (tent Gram sum).
Part B  full-overlap dual (2): the stored mixture/seed rows give s > 6.8083815 / 6.6599506
        (T = R, mass R-1) and s > 6.8187031 / 6.6700493 (T = R+1/250, mass R-1-1e-5).
        The pair maximum uses the orbit partner (n-j, n-i) of the LP directly.
Part C  full-overlap primal (3): shares H_ij = d_ij/(d_ij + d_{n-j,n-i}) from the same rows,
        complementarity checked, and bound (3) evaluated exactly in every row; the 'fixed'
        (tilted, clipped) and 'degree' (capped, formula (6)) variants likewise.
Part D  the limiting root of (1+b)q - (96/95) b q^2 = 31/32 and the limsup coefficients.
"""
import argparse
import json
import time
from fractions import Fraction as F
from math import gcd
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
Qm = 16
TENTS = {1: 4, 2: 2, 3: 7, 4: 10, 5: 5, 6: 37, 7: 10}   # percent; plus 1/4 at width 1/16
C = 2**27                                                # charge mesh of the stored rows
T0 = time.time()


def log(msg):
    print(f"[{time.time()-T0:7.1f}s] {msg}", flush=True)


# ---------------------------------------------------------------- Part A
def tent(h, x):
    x = abs(x)
    return max(F(0), 1 - x / h) / h


def W(x):
    return F(1, 4) * tent(F(1, 16), x) + sum(F(c, 100) * tent(F(h), x) for h, c in TENTS.items())


def kernel():
    w = [W(F(d, Qm)) for d in range(0, 7 * Qm + 2)]
    assert w[-1] == 0 and w[-2] == 0 and w[-3] > 0          # support |d| <= 111
    w = w[:-2]
    assert F(1, 4) + sum(F(c, 100) for c in TENTS.values()) == 1
    assert (2 * sum(w) - w[0]) / Qm == 1                    # unit integral on the mesh
    for d, wd in enumerate(w):                              # w = 4[d=0] + sum of tents
        assert wd == (4 if d == 0 else 0) + sum(F(c, 100) * max(0, Qm * h - d) / (Qm * h * h)
                                                for h, c in TENTS.items())
    # Each (Qh-|d|)_+ is the Gram kernel of the length-Qh interval indicators, so
    # G - 4I is a positive combination of Gram matrices: PSD (this is all (3) needs).
    den = 1
    for x in w:
        den = den * x.denominator // gcd(den, x.denominator)
    gi = [int(x * den) for x in w]
    assert all(F(a, den) == b for a, b in zip(gi, w))
    log(f"kernel: w0 = {w[0]}, DEN = {den}, max integer weight {max(gi)} < 2^31: {max(gi) < 2**31}")
    assert max(gi) < 2**31
    return w, gi, den


WID = 7 * Qm - 1          # 111


def products(U, gi):
    """Exact P[r, j] = sum_k gi[|j-k|] U[r, k] as a Python-int object array (DEN-scaled G U)."""
    assert U.dtype == np.int64 and int(U.min()) >= 0 and int(U.max()) < 2**28
    rows, n = U.shape
    parts = []
    for part in (U >> 14, U & (2**14 - 1)):
        # each term < 2^31 * 2^14, at most 223 terms: < 2^53
        pad = np.zeros((rows, n + 2 * WID), np.int64)
        pad[:, WID:WID + n] = part
        acc = np.zeros((rows, n), np.int64)
        for d in range(-WID, WID + 1):
            acc += gi[abs(d)] * pad[:, WID + d:WID + d + n]
        parts.append(acc)
    return parts[0].astype(object) * 2**14 + parts[1].astype(object)


def load_rows(R):
    n = Qm * R + 1
    with np.load(HERE / f"full-{R}.npz", allow_pickle=False) as z:
        d, a = z["mass_deltas"].astype(object), z["mixture"].astype(object)
    h = (n + 1) // 2
    assert d.shape == (h, n) and a.shape == (h,)
    # first differences in each axis: undo with exact (object) prefix sums
    U = np.cumsum(np.cumsum(d, axis=0), axis=1)
    # reflection: row n-1-r is row r reversed, for the rows below the middle one
    U = np.vstack((U, U[-2::-1, ::-1]))
    a = np.concatenate((a, a[-2::-1]))
    assert U.shape == (n, n) and a.shape == (n,)
    assert all(0 <= int(x) <= C for x in U.flat) and all(int(x) > 0 for x in a)
    U = U.astype(np.int64)
    # the reconstructed array is reflection invariant: U[n-1-i, n-1-j] == U[i, j]
    assert np.array_equal(U, U[::-1, ::-1])
    return U, [int(x) for x in a]


# ---------------------------------------------------------------- Part B
def dual(R, U, a, P, den):
    n = Qm * R + 1
    A = R - 1
    S = [int(x) for x in U.sum(axis=1)]
    assert all(x > 0 for x in S)
    tot = sum(a)
    # sum_i abar_i E(u_i), u_i = A U_i / S_i, E(u) = u^T G u
    UP = [sum(int(x) * y for x, y in zip(U[i].tolist(), P[i].tolist())) for i in range(n)]
    energy = sum(F(a[i] * A * A * UP[i], den * S[i] * S[i]) for i in range(n)) / tot
    # flows x_ij = (A/tot) a_i U_ij / S_i, rounded UP to the grid 1/SC (weakens the bound)
    SC = 2**31
    X = [[-((-a[i] * int(U[i, j]) * SC) // S[i]) for j in range(n)] for i in range(n)]
    Dsum = 0
    for i in range(n):
        Xi = X[i]
        for j in range(max(0, i - WID), min(n, i + WID + 1)):
            # orbit partner of (i, j) at full overlap l = n-1 is (l-j, l-i)
            m = max(Xi[j], X[n - 1 - j][n - 1 - i])
            Dsum += GI[abs(j - i)] * m
    # D = sum_{ij} w_{j-i} max(x_ij, x_partner) <= (A/(tot*SC*DEN)) * Dsum
    Dup = F(A * Dsum, tot * SC * den)
    lower = (R - energy) / Dup
    frac = F(A * 10**5 - 1, A * 10**5)
    lower_fin = (R + F(1, 250) - frac * frac * energy) / (frac * Dup)
    log(f"R={R}: mean energy {float(energy):.9f}, D <= {float(Dup):.9f}")
    log(f"R={R}: full-overlap dual  s >= {float(lower):.9f}   (T=R, mass {A})")
    log(f"R={R}: finite-test dual   s >= {float(lower_fin):.9f}   (T=R+1/250, mass {A}-1e-5)")
    claim = {32: (F("6.8083815"), F("6.8187031")), 100: (F("6.6599506"), F("6.6700493"))}[R]
    assert lower > claim[0] and lower_fin > claim[1], (float(lower), float(lower_fin))
    log(f"R={R}: Part B OK: K_* > {claim[0]-1} (published), finite-test coefficient > {claim[1]-1}")
    return S, UP


# ---------------------------------------------------------------- Part C
def read_tilt(R, name, n):
    e = json.loads((HERE / f"{name}-{R}.json").read_text())
    knots, adj = e["knots"], e["adjust"]
    assert knots[0] == 0 and knots[-1] == (n - 1) // 2 and len(adj) == len(knots)
    assert all(b > a for a, b in zip(knots, knots[1:]))
    t = []
    for i in range(n):
        dist = min(i, n - 1 - i)
        k = max(r for r in range(len(knots)) if knots[r] <= dist)
        if k == len(knots) - 1:
            t.append(adj[k])
        else:
            x0, x1 = knots[k], knots[k + 1]
            t.append(adj[k] + ((adj[k + 1] - adj[k]) * (dist - x0)) // (x1 - x0))
    assert t == t[::-1]
    return t


def primal(R, U, P, UP, den, s, loss, margin, mode="plain"):
    """Bound (3) (or (6) with caps) in every full-overlap row; returns the least excess."""
    n = Qm * R + 1
    A = R - 1
    Am = A - loss
    Ut = U.tolist()
    Pt = P.tolist()
    # level lambda_i = floor(C (R + E(c_i)) / (2A)) / C, E(c) = UP/(DEN C^2)
    L = [(R * den * C * C + UP[i]) // (2 * A * den * C) for i in range(n)]
    assert all(0 < x < 4 * C for x in L)
    fl = [[p // den for p in Pt[i]] for i in range(n)]                  # floor(C (Gc_i)_j)
    dem = [[max(0, L[i] - fl[i][j]) for j in range(n)] for i in range(n)]
    tilt = read_tilt(R, mode if mode != "plain" else "fixed", n) if mode != "plain" else None
    caps = (0, 1, 4, 10, 20, 40, 70, 100, 200, 300) if mode == "degree" else (0,)
    SH = 2**20
    worst = None
    capcount = {}
    for i in range(n):
        lo, hi = max(0, i - WID), min(n, i + WID + 1)
        # shares as exact fractions hn/hd in [0, 1], partner (n-1-j, n-1-i)
        shares = []
        for j in range(lo, hi):
            d1, d2 = dem[i][j], dem[n - 1 - j][n - 1 - i]
            hn, hd = (d1, d1 + d2) if d1 + d2 > 0 else (1, 2)
            if tilt is not None:
                hn, hd = min(hd * SH, max(0, hn * SH + (tilt[i] - tilt[j]) * hd)), hd * SH
            shares.append((hn, hd))
        if i % 97 == 0:   # complementarity H_ij + H_{l-j,l-i} = 1, recomputed from the partner row
            for j, (hn, hd) in zip(range(lo, hi), shares):
                ii, jj = n - 1 - j, n - 1 - i
                d1, d2 = dem[ii][jj], dem[n - 1 - jj][n - 1 - ii]
                pn, pd = (d1, d1 + d2) if d1 + d2 > 0 else (1, 2)
                if tilt is not None:
                    pn, pd = min(pd * SH, max(0, pn * SH + (tilt[ii] - tilt[jj]) * pd)), pd * SH
                assert F(hn, hd) + F(pn, pd) == 1
        # residual r_j = lambda - (Bc)_j in units 1/(DEN C) is rounded UP (floor of Gc)
        Ui, Li = Ut[i], L[i]
        resid = [Li * den - (fl[i][j] * den - 4 * den * Ui[j]) for j in range(n)]
        # resid_j / (DEN C) >= lambda - (Bc)_j  since floor(P/DEN)*DEN <= P
        outside = sum(max(0, resid[j]) ** 2 for j in list(range(0, lo)) + list(range(hi, n)))
        cBc = F(UP[i] - 4 * den * sum(x * x for x in Ui), den * C * C)
        base = 2 * Am * F(Li, C) - cBc
        ok = False
        for c in caps:
            sq = outside
            for j, (hn, hd) in zip(range(lo, hi), shares):
                g = GI[abs(j - i)]
                # z_j DEN C = s C min(g, g H + c DEN/10^4); floor it (weakens the bound)
                zn = min(g * hd * 10**4, g * hn * 10**4 + c * den * hd)
                z = (s.numerator * C * zn) // (s.denominator * hd * 10**4)
                t = resid[j] - z
                if t > 0:
                    sq += t * t
            bound = base - F(sq, 4 * den * den * C * C) - 2 * s * s * F(c, 10**4)
            if bound > R + margin:
                ok = True
                capcount[c] = capcount.get(c, 0) + 1
                exc = bound - R
                if worst is None or exc < worst[0]:
                    worst = (exc, i, c)
                break
        assert ok, f"row {i} fails at R={R}, s={s}, mode={mode}"
    log(f"R={R}: full-overlap {mode:6s} s={s} ({float(s):.6f}), mass loss {loss}: all {n} rows "
        f"exceed R+{margin}; least excess {float(worst[0]):.3e} at row {worst[1]}"
        + (f", caps used {dict(sorted(capcount.items()))}" if mode == "degree" else ""))
    return worst


# ---------------------------------------------------------------- Part D
def root_part():
    k = F(31, 32)

    def H(b, z):
        return (1 + b) * z - F(96, 95) * b * z * z

    def bisect(b, lo, hi, it=80):
        assert H(b, lo) < k < H(b, hi)
        for _ in range(it):
            mid = (lo + hi) / 2
            if H(b, mid) < k:
                lo = mid
            else:
                hi = mid
        return lo, hi

    for s, qlo, qhi, glo, ghi in ((F(6971, 1024), F("0.96427416538"), F("0.96427416540"),
                                   F("0.98653261"), F("0.98653263")),
                                  (F("6.8084"), F("0.96427343655"), F("0.96427343658"),
                                   F("0.98653299"), F("0.98653300"))):
        b = (s - 1) / 32
        # H increasing on [0.9, 1]: derivative 1+b-2(96/95)bz > 0 there
        assert 1 + b - 2 * F(96, 95) * b > 0
        lo, hi = bisect(b, F(9, 10), F(1))
        assert qlo < lo and hi < qhi, (float(lo), float(hi))
        # limsup <= (31/32)/sqrt(q*): glo < k/sqrt(hi) and k/sqrt(lo) < ghi
        assert glo * glo * hi < k * k and k * k < ghi * ghi * lo
        # second mean corner below the target on the bracket: q + 95 q (1-q) lambda0 < kappa
        lam0 = F(4, 10**6)
        assert qhi + 95 * (1 - qlo) * lam0 < k and lam0 < b / 95 < F(1, 100)
        log(f"root: s={float(s):.7f}, b={float(b):.9f}: q* in ({float(lo):.13f}, {float(hi):.13f}) "
            f"within ({qlo}, {qhi}); (31/32)/sqrt(q*) in ({glo}, {ghi})")


def finite_part(w0):
    """§5 finite host: gamma = 0.986539 (s = 6971/1024) and 0.986540 (s = 6.81) from N0 = ceil(q 2^512).

    Uses the outward-rounded log / root primitives and the pass parameters of the accepted
    independent verifier ../upper-threshold-k7/verify_k7.py (t-3eb84c0628), not any check.py."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("vk7", HERE.parent / "upper-threshold-k7" / "verify_k7.py")
    v = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    R, k, xi = 32, v.KAPPA, v.XI
    assert k == F(31, 32) and xi == F(1, 2**74)
    for s, gamma in ((F(6971, 1024), F(986539, 10**6)), (F("6.81"), F(986540, 10**6))):
        q = (k / gamma) ** 2
        assert F(1, 2) < q < 1
        N = -((-q.numerator * 2**512) // q.denominator)          # ceil(q 2^512)
        M = N * q.denominator // q.numerator
        assert M == 2**512 and (N - 1) * q.denominator // q.numerator < 2**512 and N <= 2**512
        m_lo, m_hi = v.root_iv(M, 2)
        m_lo = max(m_lo, F(2)**256)
        sqm_lo = v.root_iv(m_lo, 2)[0]
        inv32 = 1 / v.root_iv(M, 64)[0]                            # >= m^(-1/32)
        # transcript count, exactly as in the k7 note (independent of the third-pass width)
        p = v.root_iv(F(201, 100) * R * v.ln_hi(4 * m_hi / v.V_MISS) / (v.R_CUT * m_lo), 3)[1]
        pi = F(97, 100) * p
        count = pi * (1 + v.ln_hi(m_hi / pi))
        outs, resid = v.O0, []
        passes = list(v.PASSES)
        D, T, V, h, beta, _, Cs = passes[2]
        passes[2] = (D, T, V, h, beta, s / R, Cs)                  # third pass at width s/R
        for i, (D, T, V, h, beta, t, Cs) in enumerate(passes):
            P2 = 2 * D
            d = F(D + P2, T) + F(3 * T + (P2 + 3) * (D + P2), V)
            cp = (F(1, D) + d) / (1 - d)
            cm = (F(1, D) + F(P2, T) + F(2 * T + (P2 + 3) * P2, V)) / (1 - d)
            theta = 2 * (beta * h / (h * h - 2 * beta)) ** 2
            O = t + theta + xi
            assert O < beta and O < outs
            f = cp * outs - cm * O
            assert 0 < f < k and R * f < v.MASS
            assert v.root_iv(2 * beta, 2)[1] + beta * v.root_iv(1 + beta, 2)[1] <= Cs
            bm = (4 * h * beta * D + Cs) / sqm_lo + beta * (17 * D + 2 * V + 12 * T + 2) / m_lo
            if i == 0:
                r = 2 + 1 / m_lo + bm - (k - f) * (t + k - f)
            elif i == 1:
                r = R * R * v.W0_MID * (1 / m_lo + bm) - F(172, 1000)
            else:
                # incidence error with the coupled-shift kernel w(0) = 2929/700, plus the degree
                # rounding 2 (R/m) s max c_i, max c_i = 300/10^4; must be below the 1e-5 margin of (6)
                r = R * R * w0 * (1 / m_lo + 2 * bm) + 2 * R * s * F(3, 100) / m_lo - F(1, 10**5)
            resid.append(r)
            w_ = cp * outs
            rho = w_ / (k + outs + xi)
            assert 0 < rho < 1
            count += w_ * (1 + v.ln_hi(1 / rho))
            outs = O
            last_theta = theta
        assert resid[0] < F(-28, 1000) and resid[1] < F(-171, 1000) and resid[2] < 0
        a = k + outs + xi
        assert a == k + s / 32 + last_theta + 2 * xi
        count += 24 * inv32**5 * (1 + F(5, 16) * v.ln_hi(m_hi)) + 4 * v.ln_hi(M + 1) / m_lo
        rec = 64 * inv32**5
        xmax = 1 + 52 * inv32**4
        lam0 = F(4, 10**6)
        cross = (a - 1) / 95
        assert lam0 < cross < F(1, 100)
        y = F(10003, 10000)
        Ay, By = 1 - q + q * y, (1 - q)**2 + (1 - (1 - q)**2) * y
        assert Ay * Ay > By > Ay > 1
        e = F(1, 2**256)
        rates = []
        for x, u in ((1 - cross, a + e), (xmax, 1 + 95 * lam0 + e)):
            rate = (k - rec) * v.ln_lo(y) - (2 * x - u) * v.ln_hi(Ay) - (u - x) * v.ln_hi(By)
            rates.append(rate)
        assert count < min(rates)
        log(f"finite: s={float(s):.7f}, gamma={gamma}: N0=ceil(q 2^512) has floor(N0/q)=2^512; "
            f"residuals {', '.join(f'{float(r):.4e}' for r in resid)}; a={float(a):.9f}; "
            f"count {float(count):.5e} < corner rates {float(rates[0]):.5e}, {float(rates[1]):.5e}")
        claims = {F(986539, 10**6): (F(1181489, 10**6), F(14012, 10**13), F(15427, 10**13))}
        if gamma in claims:
            amax, cmax, rmin = claims[gamma]
            assert a < amax and count < cmax and min(rates) > rmin
            log("finite: published a < 1.181489, count < 1.4012e-9 < 1.5427e-9 < both rates: confirmed")
        else:
            assert min(rates) > F(15427, 10**13)


# ---------------------------------------------------------------- Part E (proper overlaps)
HEIGHT = 2**14
SPAN = np.arange(-WID, WID + 1)


def load_k3():
    import importlib.util
    spec = importlib.util.spec_from_file_location("vk3", HERE.parent / "upper-smaller-k3" / "verify_k3.py")
    v = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    assert v.HEIGHT == HEIGHT
    return v


def interp_floor(knots, ys, x):
    """floor of the linear interpolant of integer numerators; constant after the last knot."""
    if x >= knots[-1]:
        return ys[-1]
    k = max(t for t in range(len(knots)) if knots[t] <= x)
    return ys[k] + ((ys[k + 1] - ys[k]) * (x - knots[k])) // (knots[k + 1] - knots[k])


class Tables:
    """Share numerators H_l(i, i+d) * 2 HEIGHT for proper overlaps 0 <= l < n, from NOTES.md §3."""

    def __init__(self, R):
        self.R, self.n = R, Qm * R
        self.k3 = load_k3()
        self.orig = self.k3.Table(json.loads((HERE.parent / "upper-smaller-k3" / f"allocations-{R}.json").read_text()), self.n)
        self.patches = json.loads((HERE / f"tight-{R}.json").read_text())
        self.end = {int(k): v for k, v in json.loads((HERE / f"end-{R}.json").read_text()).items()}
        self.npz = dict(np.load(HERE / f"end-{R}.npz", allow_pickle=False))
        self.over = ({int(k): v for k, v in json.loads((HERE / "short-100.json").read_text()).items()}
                     if R == 100 else {})

    def kind(self, l):
        if l in self.end:
            return "end"
        if any(p["lo"] <= l <= p["hi"] for p in self.patches):
            return "patch"
        return "override" if l in self.over else "orig"

    def heights(self, l):
        """Ph[i][d] = own height numerator (units 2^-14) of center i, displacement d, at overlap l."""
        kind = self.kind(l)
        if kind == "end":
            m = self.end[l]
            tab = self.npz[f"l{m}"]
            assert tab.shape == (m + 1, 2 * WID + 3) and tab.dtype == np.uint16 and int(tab.max()) <= 2048
            rows = [(2 * i * m + l) // (2 * l) for i in range(l + 1)]        # floor(i m/l + 1/2)
            return 8 * tab[rows][:, 1:-1].astype(np.int64)                    # drop d = -112, 112
        if kind == "patch":
            p = next(p for p in self.patches if p["lo"] <= l <= p["hi"])
            knots, bands, hs = p["knots"], p["bands"], p["heights"]
            last, r = len(knots) - 1, knots[-1]
            assert l >= 2 * r and len(hs) == 2 * len(bands) and all(len(h) == 2 * last + 1 for h in hs)
            assert all(0 <= y <= HEIGHT for h in hs for y in h)
            out = np.zeros((l + 1, len(SPAN)), np.int64)
            for c, d in enumerate(SPAN.tolist()):
                b = 2 * (max(t for t in range(len(bands)) if bands[t] <= abs(d))) + (1 if d > 0 else 0)
                left = hs[b][:last] + [hs[b][-1]]
                right = hs[b][last:]
                for i in range(l + 1):
                    if i < r:
                        out[i, c] = interp_floor(knots, left, i)
                    else:
                        out[i, c] = interp_floor(knots, right, min(l - i, r))
            return out
        out = np.array([[self.orig.P(l, i, d) for d in SPAN.tolist()] for i in range(l + 1)], np.int64)
        return out

    def shares(self, l):
        """Hn[i, c] for j = i + SPAN[c]: 2 HEIGHT if j > l, else HEIGHT + Ph(i) - Ph(l - j)."""
        Ph = self.heights(l)
        i = np.arange(l + 1)[:, None]
        j = i + SPAN[None, :]
        partner = Ph[np.clip(l - j, 0, l), np.arange(len(SPAN))[None, :]]
        Hn = np.where(j > l, 2 * HEIGHT, HEIGHT + Ph - partner)
        if self.kind(l) == "override":
            seen = set()
            for a, k, delta in self.over[l]:
                assert 0 <= a < k <= l and (a, k) not in seen
                seen.add((a, k))
                d = l - a - k                    # (a, l-k) and its partner (k, l-a)
                assert abs(d) <= WID + 1
                if abs(d) <= WID:
                    Hn[a, d + WID] += delta
                    Hn[k, d + WID] -= delta
        assert int(Hn.min()) >= 0 and int(Hn.max()) <= 2 * HEIGHT
        # complementarity on interior orbits: H(i, j) + H(l-j, l-i) = 1
        jj = np.clip(l - (i + SPAN[None, :]), 0, l)
        inside = (i + SPAN[None, :] <= l) & (i + SPAN[None, :] >= 0)
        tot = Hn + Hn[jj, np.arange(len(SPAN))[None, :]]
        assert np.all(tot[inside] == 2 * HEIGHT)
        return Hn


def proj_cols(V, a):
    Us = -np.sort(-V, axis=0)
    css = np.cumsum(Us, axis=0) - a
    ind = np.arange(1, V.shape[0] + 1)[:, None]
    rho = V.shape[0] - np.argmax((Us - css / ind > 0)[::-1], axis=0)
    theta = css[rho - 1, np.arange(V.shape[1])] / rho
    return np.maximum(V - theta, 0)


def certify_overlap(R, l, Hn, s, Am, target, den, U0=None, iters=150):
    """Bound (3) for every center 0 <= i <= l at overlap l. Returns (least excess, i, U)."""
    n1 = Qm * R + 1
    rows = l + 1
    idx = np.arange(n1)
    Dm = idx[:, None] - idx[None, :]
    gfull = np.array([GI[abs(d)] if abs(d) <= WID else 0 for d in range(-n1 + 1, n1)], np.int64)
    Gf = gfull[Dm + n1 - 1].astype(float) / den
    try:                                   # banded G: a sparse product is ~7x cheaper (proposal only)
        import scipy.sparse as sp
        Gf = sp.csr_matrix(Gf)
    except ImportError:
        pass
    # integer score numerators: z_ij * DEN * 2 HEIGHT / s = g_|d| * Hn  (exact)
    Zn = np.zeros((rows, n1), np.int64)
    for c, d in enumerate(SPAN.tolist()):
        i0, i1 = max(0, -d), min(rows, n1 - d)
        if i0 < i1:
            Zn[np.arange(i0, i1), np.arange(i0, i1) + d] = GI[abs(d)] * Hn[i0:i1, c]
    Zf = (float(s) * Zn / (den * 2 * HEIGHT)).T                     # n1 x rows
    Af = float(Am)
    U = np.full((n1, rows), Af / n1) if U0 is None else U0
    Y, Up, tk = U.copy(), U.copy(), 1.0
    for _ in range(iters):
        Un = proj_cols(Y - (2 * (Gf @ Y + Zf)) / 32.0, Af)
        tn = (1 + (1 + 4 * tk * tk) ** 0.5) / 2
        Y = Un + ((tk - 1) / tn) * (Un - Up)
        Up, tk = Un, tn
    U = Up
    Cm = np.floor(U * C).astype(np.int64).T                          # rows x n1 charges
    P = products(Cm, GI)                                             # exact DEN-scaled G c
    # exact quantities in the unit 1/V, V = DEN C 2 HEIGHT s.den
    sd, sn = s.denominator, s.numerator
    V = den * C * 2 * HEIGHT * sd
    Co = Cm.astype(object)
    BcV = (P - 4 * den * Co) * (2 * HEIGHT * sd)                     # (Bc)_j * V
    ZV = Zn.astype(object) * (sn * C)                                # z_j * V
    b = BcV + ZV
    cBc = ((Co * (P - 4 * den * Co)).sum(axis=1))                    # c^T B c * DEN C^2
    worst = None
    for i in range(rows):
        bi = b[i]
        # lambda maximizing 2 A' lam - 1/4 sum (lam - b_j)_+^2: sum (lam - b_j)_+ = 4 A'  (float guess)
        bf = np.sort(np.array([float(x) / V for x in bi]))
        target_sum, lam = 4 * float(Am), None
        cs = np.cumsum(bf)
        for k in range(1, len(bf) + 1):
            cand = (target_sum + cs[k - 1]) / k
            if k == len(bf) or cand <= bf[k]:
                lam = cand
                break
        L = int(lam * V)
        if L <= 0:
            raise ArithmeticError(f"lambda <= 0 at R={R}, l={l}, i={i}")
        sq = sum((L - x) ** 2 for x in bi if L > x)
        bound = 2 * Am * F(L, V) - F(int(cBc[i]), den * C * C) - F(sq, 4 * V * V)
        exc = bound - R
        if not exc > target:
            raise ArithmeticError(f"FAIL R={R} l={l} i={i}: excess {float(exc):.3e} <= {float(target)}")
        if worst is None or exc < worst[0]:
            worst = (exc, i)
    return worst[0], worst[1], U


def proper_part(R, spec, den, finite=False):
    n = Qm * R
    tabs = Tables(R)
    if finite:
        s, target = {32: F(27929, 4096), 100: F(6830, 1024)}[R], F(1, 250)
    else:
        s, target = {32: F(6971, 1024), 100: F(6819, 1024)}[R], F(1, 10**5)
    Am = F(R - 1) - F(1, 10**5)
    if spec == "all":
        ls = list(range(n))
    elif spec.startswith("stride:"):
        k = int(spec.split(":")[1])
        ls = sorted(set(range(0, n, k)) | {n - 1})
    elif spec == "boundaries":
        S_ = set(range(0, 25)) | set(tabs.end) | set(tabs.over)
        for p in tabs.patches:
            S_ |= {p["lo"], p["hi"], (p["lo"] + p["hi"]) // 2}
        for e in tabs.orig.entries:
            S_ |= {e["lo"], e["hi"]}
        ls = sorted(x for x in S_ if 0 <= x < n)
    else:
        ls = sorted(int(x) for x in spec.split(","))
    overall, pairs, U = None, 0, None
    kinds = {}
    for l in ls:
        Hn = tabs.shares(l)
        U0 = None
        if U is not None and U.shape[1] == l:
            U0 = np.hstack((U, U[:, -1:]))
        exc, i, U = certify_overlap(R, l, Hn, s, Am, target, den, U0, iters=150 if U0 is None else 80)
        pairs += l + 1
        kinds[tabs.kind(l)] = kinds.get(tabs.kind(l), 0) + 1
        if overall is None or exc < overall[0]:
            overall = (exc, i, l)
        if l % 32 == 0 or l == ls[-1] or len(ls) <= 120:
            log(f"R={R} {'finite' if finite else 'tight'} l={l} ({tabs.kind(l)}): all {l+1} centers pass; "
                f"least excess so far {float(overall[0]):.3e} at (i,l)={overall[1:]}")
    log(f"PROPER R={R} s={s} target R+{target}: {len(ls)} overlaps ({kinds}), {pairs} center/overlap pairs "
        f"certified exactly; least excess {float(overall[0]):.4e} at (i,l)={overall[1:]}")


GI = None


def main():
    global GI
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", default="kernel,dual,primal,root,finite")
    ap.add_argument("--row", type=int, choices=(32, 100))
    ap.add_argument("--proper", default="", help="R:spec[:finite], spec = all | boundaries | stride:k | l1,l2,...")
    args = ap.parse_args()
    parts = set(args.part.split(","))
    w, GI, den = kernel()
    if "root" in parts:
        root_part()
    if "finite" in parts:
        finite_part(w[0])
    if args.proper:
        bits = args.proper.split(":")
        R = int(bits[0])
        fin = bits[-1] == "finite"
        spec = ":".join(bits[1:-1] if fin else bits[1:])
        proper_part(R, spec, den, fin)
        return
    for R in ([args.row] if args.row else [32, 100]):
        if not parts & {"dual", "primal"}:
            break
        U, a = load_rows(R)
        P = products(U, GI)
        log(f"R={R}: rows loaded and G U computed exactly ({U.shape[0]}x{U.shape[1]})")
        S, UP = dual(R, U, a, P, den)
        if "primal" in parts:
            e5 = F(1, 10**5)
            primal(R, U, P, UP, den, {32: F("6.8084"), 100: F("6.66")}[R], F(0), F(0))
            primal(R, U, P, UP, den, {32: F("6.8189"), 100: F("6.6703")}[R], e5, F(1, 250), "fixed")
            primal(R, U, P, UP, den, {32: F(6971, 1024), 100: F(6819, 1024)}[R], e5, e5, "degree")
            if R == 32:
                primal(R, U, P, UP, den, F("6.81"), e5, e5)
    log("done")


if __name__ == "__main__":
    main()
