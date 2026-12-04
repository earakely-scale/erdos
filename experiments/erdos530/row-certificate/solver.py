"""Independent recomputation of the certificates in NOTES.md (upper-smaller-k).

Written for the verification task t-ae1b647bae without importing check.py.
What differs from check.py:

* Witness charges come from a different floating solver (conjugate gradients
  on the free coordinates with a cumulative-sum kernel product, then a
  drop-negative active-set loop).  check.py uses a Cholesky factor of the
  Toeplitz matrix and a tangent matrix.  Charges are only witnesses.
* The exact kernel product uses the identity  (L-|k|)_+ = box_L * box_L
  (two cumulative sums) in int64 under an explicit overflow guard, and is
  compared with a direct big-integer matrix product on sample cells.
  check.py uses a second-difference recurrence.
* Ordinates are rounded down at scale 2^24 (check.py: 2^20), and the
  piecewise-linear minorant is tested directly against formula (2) of the
  note at random rational (t, y), without the grid.
* The counting lemma is tested through the collision count
  sum_d f(d)(f(d)-1) itself on random Sidon seeds, cuts and sets B.

Run from the repository root (Python 3.10+, NumPy):

    python3 -B experiments/erdos530/upper-smaller-k/verify_independent.py
"""

import random
import sys
import time
from fractions import Fraction as Fr
from math import isqrt, lcm, log

import numpy as np

WIDTHS = [Fr(48), Fr(24), Fr(12), Fr(6), Fr(3), Fr(3, 2), Fr(1, 2)]
ROWS = {
    100: dict(s=Fr("38.49"), b=15, q=30, beta=326, K=Fr("37.5"), c=511,
              fwd="0.75 9.5 11.75 29 32.5 36.25 8",
              rev="0 0 4 2.75 7.5 22.5 4.25"),
    135: dict(s=Fr("36.89"), b=19, q=28, beta=298, K=Fr("35.9"), c=428,
              fwd="1.34 6.71 12.7 23.37 29.61 31.75 7.09",
              rev="0 0.02 3.48 1.69 7.19 24.2 3.76"),
}
SHARE_F, SHARE_R = Fr(13, 25), Fr(12, 25)
r_CUT = Fr(1, 10**4)
HOST = 10**14
ZS = 2**24          # scale of the ordinates
AS = 2**20          # scale of the charges


def g(w):
    """min over integers j >= 1 of j - 1 + w/j, exactly."""
    j0 = isqrt(int(w))
    best = None
    for j in range(max(1, j0 - 2), j0 + 4):
        v = j - 1 + Fr(w) / j
        if best is None or v < best[0]:
            best = (v, j)
    v, j = best
    assert j * (j - 1) <= w <= j * (j + 1)
    return v


class Row:
    def __init__(self, R):
        d = ROWS[R]
        self.R, self.s, self.b, self.q, self.beta = R, d["s"], d["b"], d["q"], d["beta"]
        self.K, self.cden = d["K"], d["c"]
        self.fwd = [Fr(x) for x in d["fwd"].split()]
        self.rev = [Fr(x) for x in d["rev"].split()]
        assert len(self.fwd) == len(self.rev) == len(WIDTHS)
        self.h = Fr(1, self.q)
        self.Ls = [w * self.q for w in WIDTHS]
        assert all(L.denominator == 1 for L in self.Ls)
        self.Ls = [int(L) for L in self.Ls]
        self.n = R * self.q + 2                    # nodes 0..Rq+1
        self.tot = [a + c for a, c in zip(self.fwd, self.rev)]
        self.spike = Fr(self.beta * self.q)        # height of the width-h tent
        self.L_int = sum(c * w for c, w in zip(self.tot, WIDTHS)) + self.beta
        self.W0 = sum(self.tot) + self.spike
        self.gstar = g(max(sum(self.fwd) + self.spike * SHARE_F,
                           sum(self.rev) + self.spike * SHARE_R))
        # integer kernel: Dn * W(kh) = sum slope_L (L-k)_+  + [k=0] diag
        self.Dn = lcm(*self.Ls) * lcm(*(c.denominator for c in self.tot))
        self.slopes = []
        for L, c in zip(self.Ls, self.tot):
            sl = c * self.Dn / L
            assert sl.denominator == 1
            self.slopes.append(int(sl))
        self.diag = int(self.spike * self.Dn)
        self.col = [sum(sl * max(0, L - k) for sl, L in zip(self.slopes, self.Ls))
                    + (self.diag if k == 0 else 0) for k in range(self.n)]
        # scores s*g_+-(kh), rounded down at scale ZS
        self.plus = np.array([self._score(self.fwd, SHARE_F, k) for k in range(self.n)],
                             dtype=np.int64)
        self.minus = np.array([self._score(self.rev, SHARE_R, k) for k in range(self.n)],
                              dtype=np.int64)
        self.Dq = (R - 2 * self.b) * self.q
        # index tables for the cumulative-sum product
        self.tables = []
        for L in self.Ls:
            t = np.arange(self.n + L - 1)
            self.tables.append((L, np.minimum(t + 1, self.n), np.maximum(t - L + 1, 0)))

    def w(self, heights, share, v):
        """Exact kernel at real distance v >= 0."""
        val = sum(c * max(Fr(0), 1 - v / lam) for c, lam in zip(heights, WIDTHS))
        return val + self.spike * share * max(Fr(0), 1 - v / self.h)

    def _score(self, heights, share, k):
        return (ZS * self.s * g(self.w(heights, share, k * self.h))).__floor__()

    def cdf(self, j):
        return np.clip(j - self.b * self.q, 0, self.Dq)

    def ordinates(self, i):
        """Integer lower ordinates z_j (scale ZS) for the center cell ending at ih."""
        j = np.arange(self.n)
        dist = np.abs(j - i)
        P, Mn = self.plus[dist], self.minus[dist]
        lo, hi = int(self.cdf(i - 1)), int(self.cdf(i))
        D2 = 2 * self.Dq
        right = ((D2 - hi - self.cdf(j + 1)) * P + 2 * lo * Mn) // D2
        left = ((lo + self.cdf(j - 2)) * P + 2 * (self.Dq - hi) * Mn) // D2
        return np.where(j > i, right, np.where(j < i, left, np.minimum(left, right)))

    def product(self, X, floating):
        """G X for columns of X; float (true scale) or int64 (scale Dn)."""
        n = self.n
        S = np.zeros((n + 1,) + X.shape[1:], dtype=X.dtype)
        np.cumsum(X, axis=0, out=S[1:])
        out = (float(self.spike) if floating else self.diag) * X
        for (L, hi, lo), sl, c in zip(self.tables, self.slopes, self.tot):
            box = S[hi] - S[lo]
            Bc = np.zeros((n + L,) + X.shape[1:], dtype=X.dtype)
            np.cumsum(box, axis=0, out=Bc[1:])
            out += (float(c) / L if floating else sl) * (Bc[L:L + n] - Bc[:n])
        return out

    # ---- floating witness search -------------------------------------
    def cg(self, mask, rhs, iters=45):
        x = np.zeros_like(rhs)
        res = rhs * mask
        p = res.copy()
        rs = (res * res).sum(0)
        for _ in range(iters):
            Ap = mask * self.product(p, True)
            alpha = rs / np.maximum((p * Ap).sum(0), 1e-300)
            x += alpha * p
            res -= alpha * Ap
            rs_new = (res * res).sum(0)
            p = res + (rs_new / np.maximum(rs, 1e-300)) * p
            rs = rs_new
        return x

    def witnesses(self, Z):
        """Columns of Z are float ordinates; return float charges."""
        n, B = Z.shape
        mask = np.ones((n, B))
        for _ in range(25):
            sol = self.cg(np.hstack([mask, mask]), np.hstack([mask, Z * mask]))
            p, qv = sol[:, :B], sol[:, B:]
            level = (self.R - 1 + qv.sum(0)) / p.sum(0)
            a = level * p - qv
            neg = (a < -1e-9) & (mask > 0)
            if not neg.any():
                break
            mask[neg] = 0.0
        return a * mask


def check_cover(R, batch=48, out=sys.stdout):
    row = Row(R)
    q, n, s = row.q, row.n, row.s
    cells = R * q // 2 + 1
    assert R * q % 2 == 0
    const = R * row.L_int + row.W0 / HOST + 2 * s * (s + r_CUT * row.gstar)
    weight = row.Dn * sum(c * w * q for c, w in zip(row.tot, WIDTHS)) + row.diag
    worst = None
    direct_cells = {0, cells // 2, 820 if R == 100 else 1337, cells - 1}
    t0 = time.time()
    for first in range(0, cells, batch):
        idx = list(range(first, min(first + batch, cells)))
        Zi = np.stack([row.ordinates(i) for i in idx], axis=1)
        a = row.witnesses(Zi.astype(float) / ZS)
        A = np.rint(a * AS).astype(np.int64)
        # ---- everything below is exact ----
        mass = int(np.abs(A).sum(0).max())
        assert mass * int(weight) < 2**62, "int64 guard"
        prod = row.product(A, False)
        for c, i in enumerate(idx):
            Ac, pc, zc = A[:, c].tolist(), prod[:, c].tolist(), Zi[:, c].tolist()
            if i in direct_cells:
                for jj in range(0, n, 7):
                    lo, hi = max(0, jj - row.Ls[0]), min(n, jj + row.Ls[0] + 1)
                    assert pc[jj] == sum(row.col[abs(jj - k)] * Ac[k] for k in range(lo, hi))
            # level at common scale Dn*ZS : (ZS/AS)*prod + Dn*z
            lvl = min((ZS // AS) * p + row.Dn * z for p, z in zip(pc, zc))
            assert lvl > 0
            level = Fr(lvl, row.Dn * ZS)
            energy = Fr(sum(x * y for x, y in zip(Ac, pc)), row.Dn * AS * AS)
            surplus = (2 * (R - 1) * level - energy - const) / (2 * s)
            assert surplus > 0, (R, i, float(surplus))
            if worst is None or surplus < worst[0]:
                worst = (surplus, i)
    print(f"R={R}: s={s}, K={row.K}, L={row.L_int}, W(0)={row.W0}, g*={float(row.gstar):.6f}, "
          f"nodes={n}, cells={cells}: ALL PASS (6); least surplus/(2s) = "
          f"{float(worst[0]):.6f} (floor {int(worst[0] * 1000)}/1000) at cell {worst[1]} "
          f"[{time.time() - t0:.0f}s]", file=out, flush=True)
    assert s - 1 + Fr(1, R * HOST) < row.K
    return row


def check_minorant(row, samples, rng, out=sys.stdout):
    """Test the interpolated ordinates against formula (2) at random points."""
    R, q, h, s, b = row.R, row.q, row.h, row.s, row.b

    def C(u):
        return min(Fr(1), max(Fr(0), (u - b) / Fr(R - 2 * b)))

    def Z(t, y):
        v = abs(y - t)
        gp = g(row.w(row.fwd, SHARE_F, v))
        gm = g(row.w(row.rev, SHARE_R, v))
        if y > t:
            return (1 - (C(t) + C(y)) / 2) * gp + C(t) * gm
        return ((C(t) + C(y)) / 2) * gp + (1 - C(t)) * gm

    least = None
    positive = close = 0
    cache = {}
    for trial in range(samples):
        mode = trial % 4
        t = Fr(rng.randrange(1, R * 10**6 // 2), 10**6)
        if mode == 1:
            t = Fr(b) + Fr(rng.randrange(-2000, 2000), 10**4)      # near the cut edge
        if mode == 2:
            t = Fr(rng.randrange(1, 3000), 10**5)                  # near the endpoint
        t = min(max(t, Fr(1, 10**9)), Fr(R, 2))
        y = Fr(rng.randrange(0, R * 10**6 + 1), 10**6)
        if mode == 3 or trial % 5 == 0:
            y = min(Fr(R), max(Fr(0), t + Fr(rng.randrange(-30000, 30000), 10**5)))
        if y == t:
            continue
        i = -((-t) // h)                   # ceil(t/h)
        i = int(i)
        if i not in cache:
            cache[i] = row.ordinates(i).tolist()
        z = cache[i]
        yy = y + i * h - t                 # translated location
        j = int(yy // h)
        theta = yy / h - j
        assert 0 <= j <= R * q and (j + 1 < row.n)
        interp = ((1 - theta) * z[j] + theta * z[j + 1]) / ZS
        true = s * Z(t, y)
        gap = true - interp
        assert gap >= 0, (float(t), float(y), float(gap))
        if interp > 0:
            positive += 1
            rel = gap / true
            if least is None or rel < least:
                least = rel
            if rel < Fr(1, 100):
                close += 1
    print(f"R={R}: minorant <= s*Z_t(y) at {samples} random rational (t,y), never violated; "
          f"{positive} samples have a positive ordinate, {close} of them within 1% of "
          f"the true value, least relative gap {float(least):.2e}", file=out, flush=True)


def check_counting(rng, out=sys.stdout):
    """sum over the two coins of sum_d f(d)(f(d)-1) <= 2|B|(|B|-1), all cuts."""
    cases = 0
    for _ in range(4000):
        M = rng.randrange(6, 19)
        seed, sums = [], set()
        for a in rng.sample(range(1, M + 1), M):
            new = {a + c for c in seed} | {2 * a}
            if not (new & sums) and rng.random() < 0.8:
                seed.append(a)
                sums |= new
        if not seed:
            continue
        outside = [x for x in range(1, M + 1) if x not in seed]
        if len(outside) < 2:
            continue
        B = rng.sample(outside, rng.randrange(2, len(outside) + 1))
        for cut in range(0, M + 1):            # x <= cut is "left", orientation +1
            total = 0
            for chosen_left in (True, False):
                f = {}
                for x in B:
                    x_left = x <= cut
                    eps = 1 if x_left else -1
                    for a in seed:
                        a_left = a <= cut
                        if x_left == chosen_left or a_left == x_left:
                            d = eps * (a - x)
                            f[d] = f.get(d, 0) + 1
                total += sum(v * (v - 1) for v in f.values())
            assert total <= 2 * len(B) * (len(B) - 1), (seed, B, cut)
            cases += 1
    print(f"Counting lemma: coin-averaged collisions <= |B|(|B|-1) on {cases} "
          f"(seed, B, cut) cases", file=out, flush=True)


def check_constants(R, out=sys.stdout):
    d = ROWS[R]
    sigma, K, s = Fr(1, R), d["K"], d["s"]
    g0, eta, z = Fr(3, 10**5), Fr(1, 10**8), Fr(1, 50000)
    delta = (sigma + g0) / (1 - K * sigma)
    u = 1 - delta - eta
    assert s - 1 + sigma / HOST < K                      # coefficient from |E| < s tau m
    assert delta - sigma - K * sigma * delta == g0
    assert 1 - 2 * delta + delta * (1 + K * sigma) == 1 - sigma - g0   # cover bound
    assert 0 < delta < Fr(1, 2) < u < 1 and 1 + K * sigma < 2 and delta <= u
    m0, N0 = 2**181, 2**362
    assert m0 * m0 == N0 and m0 * sigma**2 >= HOST and m0 >= 81
    # p^3 r tau m / 162 = 2 log M
    assert Fr(3240000) * r_CUT / 162 == 2
    # rational upper bounds at m0
    assert Fr(3, 2)**8 < 2**5 and 8 * 22 + 5 == 181      # m0^(1/8) > 2^22 * 3/2
    em = Fr(52 * 2, 3 * 2**22) + Fr(64, 2**45)           # 4*45 = 180 <= 181
    assert em + z < g0
    log2 = Fr(7, 10)
    assert sum(log2**k / Fr(1 * [1, 1, 2, 6][k]) for k in range(4)) > 2    # exp(7/10) > 2
    assert 362 * log2 < 256                              # 2 log m0 < 256
    assert Fr(3240000) / sigma < (2**11)**3 and 256**4 < (2**11)**3 and 3 * 60 <= 181
    Bm = Fr(2 * 2**11 * 2**11, 2**60) + Fr(256, m0)
    assert Bm == Fr(1, 2**37) + Fr(256, 2**181)
    assert Fr(19, 16)**4 < 2 and 4 * 45 + 1 == 181       # m0^(1/4) > 2^45 * 19/16
    Pm = 96 * 181 * log2 * Fr(16, 19 * 2**45)
    assert Bm + Pm < z * z - Fr(1, 10**11)
    assert Fr(m0, 10**11) > 2                            # exp(-m/10^11) < e^-2 < 1/4
    assert eta * N0 >= 2 and 4 < Fr(1, 4) * eta**2 * N0  # Chebyshev
    c = Fr(1, d["c"])
    assert (1 - sigma)**2 < (1 - c)**2 * u
    best = d["c"]
    while (1 - sigma)**2 < (1 - Fr(1, best - 1))**2 * u:
        best -= 1
    # floating values of the true quantities at m0, for comparison only
    lm = 181 * log(2)
    fm = float(m0)
    em_f = 52 * fm**-0.125 + 64 * fm**-0.25
    Bm_f = 2 * (3240000 * R)**(1 / 3) * (2 * lm)**(4 / 3) * fm**(-1 / 3) + 2 * lm / fm
    Pm_f = 96 * fm**-0.25 * lm
    print(f"R={R}: delta={delta}, u={u}, saving 1/{d['c']} holds at N>=2^362 "
          f"(largest saving of the form 1/n from this row: 1/{best}); "
          f"e_m+z<= {float(em + z):.6e} < {float(g0):.1e}; "
          f"B_m+P_m/m <= {float(Bm + Pm):.6e} < {float(z * z - Fr(1, 10**11)):.2e}; "
          f"float values at m0: e_m={em_f:.4e}, B_m={Bm_f:.4e}, P_m/m={Pm_f:.4e}",
          file=out, flush=True)
    assert em_f <= float(em) and Bm_f <= float(Bm) and Pm_f <= float(Pm)


def check_endpoint(out=sys.stdout):
    def H(qv):
        return sum((1 - j * qv)**2 / j for j in range(1, int(1 / qv) + 1) if j * qv < 1)
    s = Fr(23, 2)
    kappa, R = Fr(99, 100), 100
    q0 = R * (1 - kappa**2) / (kappa * s)
    assert q0 == Fr(199, 99) / s and Fr(1, 6) < q0 < Fr(1, 5)
    assert H(q0) == Fr(137, 60) - 10 * q0 + 15 * q0**2 == Fr(34347097, 34564860) < 1
    # sup_v (g(v) - p v) = 2 sum_j (1 - j p)_+ on a grid of p and many v
    for p in (Fr(1, 3), Fr(2, 11), Fr(398, 2277), Fr(1, 10), Fr(7, 100)):
        sup = max(g(Fr(v, 4)) - p * Fr(v, 4) for v in range(0, 4000))
        assert sup == 2 * sum(max(Fr(0), 1 - j * p) for j in range(1, 200)), p
    # crossing: 15 q^2 - 10 q + 77/60 = 0 at q = (10 - sqrt 23)/30
    lo, hi = Fr(479583, 10**5), Fr(479584, 10**5)
    assert lo * lo < 23 < hi * hi
    for root, sign in (((10 - hi) / 30, 1), ((10 - lo) / 30, -1)):
        assert sign * (15 * root**2 - 10 * root + Fr(77, 60)) > 0
    s_low, s_high = 5970 / (99 * (10 - lo)), 5970 / (99 * (10 - hi))
    assert s_low < s_high < Fr(1159, 100) and s_low > Fr(1158, 100)
    assert H(Fr(199, 99) / Fr(1158, 100)) < 1 < H(Fr(199, 99) / Fr(1159, 100))
    print(f"Endpoint: H(q0) at s=23/2 is {H(q0)} < 1; threshold "
          f"5970/(99(10-sqrt 23)) in ({float(s_low):.6f}, {float(s_high):.6f})",
          file=out, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    rng = random.Random(530)
    check_counting(rng)
    check_endpoint()
    for R in (100, 135):
        check_constants(R)
    which = [int(a) for a in sys.argv[1:]] or [100, 135]
    for R in which:
        row = check_cover(R)
        check_minorant(row, 4000, rng)
    print("verify_independent: all checks passed for rows", which)
