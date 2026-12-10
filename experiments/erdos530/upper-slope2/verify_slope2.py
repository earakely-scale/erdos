#!/usr/bin/env python3
"""Independent exact re-check of upper-slope2/NOTES.md (Erdos #530, slope 216000/29243).

Written from the NOTES text only: it does not import or read check.py or
certificate.py.  Decisions use fractions.Fraction or exact integers.  Square
roots, cube roots and logarithms are dyadic enclosures at PREC bits, rounded
against each test.

Parts
  A  constants, (2), Lemma 6 inequality, phase pairing of Section 2 (exact),
     weighted window inequality (random tests), the six rows of Sections 5-6.
  B  Lemma 4: own transfer table from the NOTES, own trial charges, exact
     integer test of (6) on shift blocks, with the cut/stretch extension.
     `--lemma4 all` replays every case; `--lemma4 sample K` a random sample.

Usage: python3 -B verify_slope2.py [--lemma4 all | --lemma4 sample K [seed]]
"""
from fractions import Fraction as F
import math
import sys

PREC = 1400
SCALE = 1 << PREC


def up(x):
    x = F(x)
    return F(-((-x.numerator * SCALE) // x.denominator), SCALE)


def sqrt_up(x):
    x = F(x)
    assert x >= 0
    v = -((-x.numerator * SCALE * SCALE) // x.denominator)
    s = math.isqrt(v)
    if s * s < v:
        s += 1
    return F(s, SCALE)


def sqrt_dn(x):
    x = F(x)
    assert x >= 0
    return F(math.isqrt((x.numerator * SCALE * SCALE) // x.denominator), SCALE)


def icbrt_floor(n):
    if n == 0:
        return 0
    s = 1 << ((n.bit_length() + 2) // 3)
    while True:  # Newton from above
        t = (2 * s + n // (s * s)) // 3
        if t >= s:
            break
        s = t
    while s * s * s > n:
        s -= 1
    while (s + 1) ** 3 <= n:
        s += 1
    return s


def cbrt_up(x):
    x = F(x)
    v = -((-x.numerator * SCALE ** 3) // x.denominator)
    s = icbrt_floor(v)
    if s ** 3 < v:
        s += 1
    return F(s, SCALE)


def _log_series_up(y):
    """Upper bound for log y, 1 <= y <= 2, by 2*atanh((y-1)/(y+1))."""
    assert 1 <= y <= 2
    # integer fixed point in units of 1/SCALE, every step rounded up
    x = (y - 1) / (y + 1)
    s = -((-x.numerator * SCALE) // x.denominator)       # >= s*SCALE
    s2 = -((-s * s) // SCALE)                             # >= s^2*SCALE
    assert s2 < SCALE
    total = 0
    term = s  # >= s^(2j+1)*SCALE
    j = 0
    while term > 4:
        total += -((-term) // (2 * j + 1))
        term = -((-term * s2) // SCALE)
        j += 1
    # sum_{i>=j} s^(2i+1)/(2i+1) <= s^(2j+1)/((2j+1)(1-s^2))
    tail = -((-term * SCALE) // ((2 * j + 1) * (SCALE - s2)))
    return F(2 * (total + tail), SCALE)


LN2_UP = _log_series_up(F(2))


_LOG_CACHE = {}


def log_up(x):
    """Upper bound for log x, x >= 1 rational."""
    x = F(x)
    if x in _LOG_CACHE:
        return _LOG_CACHE[x]
    _LOG_CACHE[x] = v = _log_up(x)
    return v


def _log_up(x):
    assert x >= 1
    k = max(x.numerator.bit_length() - x.denominator.bit_length(), 0)
    while k > 0 and F(1 << k) > x:
        k -= 1
    while F(1 << (k + 1)) <= x:
        k += 1
    y = x / (1 << k)
    assert 1 <= y < 2
    return k * LN2_UP + _log_series_up(y)


# sanity of the enclosures against floats
assert abs(float(LN2_UP) - math.log(2)) < 1e-15 and LN2_UP > F(6931471805599453, 10 ** 16)
for _v in (F(3), F(59), F(10 ** 40 + 7, 3), F(2) ** 300):
    assert 0 <= float(log_up(_v)) - math.log(float(_v)) < 1e-9
assert sqrt_dn(2) ** 2 <= 2 <= sqrt_up(2) ** 2
assert cbrt_up(F(10, 3)) ** 3 >= F(10, 3) > (cbrt_up(F(10, 3)) - F(1, SCALE)) ** 3


# ---------------------------------------------------------------- Part A
d = 240                       # grid density
beta = F(271, 1000)
R_min = F(288, d)             # n >= 288, n divisible by 8  ->  R in (1/30) Z
rho = F(8, 2 * d)             # half the radius spacing 1/30
delta = (beta - rho ** 2 / R_min) / 2
q = 1 - delta
s = 1 / delta
xi = F(1, 128)
A = F(19, 10)
C = F(33, 32)
WINDOWS = [(42, 54), (108, 99), (132, 89), (156, 332), (192, 163)]
a_diag = F(287, 1024)


def K(r):
    """Node kernel K_r of Section 2 (exact)."""
    r = abs(r)
    return (a_diag if r == 0 else 0) + sum(F(w * max(k - r, 0), 1024 * k * k) for k, w in WINDOWS)


def broadK(r):
    r = abs(r)
    return sum(F(w * max(k - r, 0), 1024 * k * k) for k, w in WINDOWS)


W0 = d * K(0)


def T(z, b):
    return z * z + b * (2 * z - F(5, 2) * (1 + xi - z))


def global_checks():
    g = {}
    g["delta = (beta - rho^2/R_min)/2 = 29243/216000, q = 186757/216000"] = (
        delta == F(29243, 216000) and q == F(186757, 216000))
    g["s = 216000/29243 < 256000/31099 (preceding slope)"] = s == F(216000, 29243) < F(256000, 31099)
    g["sqrt(q) < 0.92984716 (and > 0.92984715)"] = F(92984715, 10 ** 8) ** 2 < q < F(92984716, 10 ** 8) ** 2
    g["R_min = 6/5 = 1/(5/6), rho = 1/60 = half of 1/30"] = R_min == F(6, 5) and rho == F(1, 60)
    g["sum_r K_r = 1 (integral of W is one)"] = K(0) + 2 * sum(K(r) for r in range(1, 200)) == 1
    g["K_r = 0 for r >= 192, decreasing on r >= 0"] = (K(192) == 0 and
                                                      all(K(r) >= K(r + 1) for r in range(0, 200)))
    # (1) at theta = xi with e0 <= xi^2: sqrt((1+xi)(1+e0/xi)) <= 1+xi; 1/(sqrt2-1) = sqrt2+1 < 5/2
    g["1/(sqrt2-1) < 5/2  (sqrt2 < 3/2)"] = F(9, 4) > 2
    g["braces 2z-(5/2)(1+xi-z) > 0 for z >= 43/50"] = 2 * F(43, 50) - F(5, 2) * (1 + xi - F(43, 50)) > 0
    g["(2a) T(43/50, 1) > 2 + xi^2"] = T(F(43, 50), 1) > 2 + xi ** 2
    g["(2b) T(1-delta b, b) > 2+xi^2 at b = 5/6 and b = 1"] = all(
        T(1 - delta * b, b) > 2 + xi ** 2 for b in (F(5, 6), F(1)))
    g["(2b) b^2 coefficient delta^2 - 9 delta/2 < 0 (concave in b)"] = delta ** 2 - F(9, 2) * delta < 0
    # direct expansion of the b^2 coefficient of T(1-delta b, b)
    bb = [T(1 - delta * F(t), F(t)) for t in (0, 1, 2)]
    g["(2b) second difference of T(1-delta b,b) = 2(delta^2 - 9delta/2)"] = (
        bb[2] - 2 * bb[1] + bb[0] == 2 * (delta ** 2 - F(9, 2) * delta))
    g["(2b) 1 - delta >= 43/50 (monotonicity region)"] = 1 - delta >= F(43, 50)
    # (2b) also on a fine grid of b (sanity of the endpoint argument)
    g["(2b) on 1001 grid points of [5/6, 1]"] = all(
        T(1 - delta * b, b) > 2 + xi ** 2 for b in (F(5, 6) + F(i, 6006) for i in range(1001)))
    g["Lemma 6: (q-1/1024)^2 > (1+1/16-q^2/2+1/4096)(1+9/120)"] = (
        (q - F(1, 1024)) ** 2 > (1 + F(1, 16) - q * q / 2 + F(1, 4096)) * (1 + F(9, 120)))
    g["Lemma 6: 16 cells * 12m + 9m/10 <= 193m"] = 16 * 12 + F(9, 10) <= 193
    g["first pass progression 39*2^3 < 18^2; final 39 A^3 < 17^2"] = 39 * 8 < 18 ** 2 and 39 * A ** 3 < 17 ** 2
    g["q(1+delta) = 1 - delta^2 (Bernoulli step)"] = q * (1 + delta) == 1 - delta ** 2
    g["q > 1/2 (p_v(1-p_v) <= q delta; M <= N/q <= 2N)"] = q > F(1, 2)
    g["1 + rho + 1/128 < C"] = 1 + rho + F(1, 128) < C
    # Theorem 5 endgame: x > q forces s(1-x) < 1
    g["Theorem 5: (beta - rho^2/R_min) b = 2 delta b"] = beta - rho ** 2 / R_min == 2 * delta
    return g


def phase_pairing_fixture(trials=60, seed=1):
    """Section 2: Q_{v'}(g(z)) = G(Q_v(z)) for an integer isometry G, the
    phase map is invertible by g^{-1}, and for a surviving double the two
    phase averages of (3) sum to 2W(z-y).  Exact: the phase interval is split
    at every breakpoint, and the transfer P is an arbitrary table (the claim
    does not depend on its values)."""
    import random
    rnd = random.Random(seed)
    n = 300
    P = {(r, t): F(rnd.randint(0, 50), 7) for r in range(400) for t in range(n + 1)}
    def e(j):
        return min(j, n - j)
    def W(x):  # W(x) = d K at x in node units, interpolated
        x = abs(x)
        r = math.floor(x)
        f = x - r
        return d * ((1 - f) * K(r) + f * K(r + 1))
    count = 0
    for _ in range(trials):
        eps = rnd.choice((1, -1))
        y = F(rnd.randint(1, 140 * 97), 97)       # node units: dz
        z = y + F(rnd.randint(-180 * 89, 180 * 89), 89)
        c = F(rnd.randint(0, 299 * 53), 53)      # d*c (node units)
        def g(t):
            return eps * t + c
        if not (0 < z < n and 0 < g(z) < n and 0 < g(y) < n):
            continue
        def avg(yy, zz, ee, cc):
            gg = lambda t: ee * t + cc
            # breakpoints: the source floors jump where yy + v or zz + v is an
            # integer, the image phase where ee v - cc is; the image floors
            # then follow from the isometry asserted below
            cuts = {F(0), F(1)}
            for kk in range(-3, 4):
                cuts.add(((kk + cc) * ee) % 1)
            for t in (yy, zz):
                for kk in range(-3, 4):
                    cuts.add((kk - t) % 1)
            tot = F(0)
            cuts = sorted(x for x in cuts if 0 <= x <= 1)
            for lo, hi in zip(cuts, cuts[1:]):
                if lo == hi:
                    continue
                v = (lo + hi) / 2
                vp = (ee * v - cc) % 1
                i, j = math.floor(yy + v), math.floor(zz + v)
                Gi, Gj = math.floor(gg(yy) + vp), math.floor(gg(zz) + vp)
                assert Gj - Gi == ee * (j - i)          # integer isometry of sign ee
                assert (ee * vp + ee * cc) % 1 == v     # inverse phase map
                r = abs(j - i)
                w = d * K(r)
                if 0 <= Gj <= n:
                    w += P[r, min(e(i), 135)] - P[r, min(e(Gj), 135)]
                else:
                    w *= 2
                tot += (hi - lo) * w
            return tot
        first = avg(y, z, eps, c)
        # partner incidence: outsider at g(z), seed point g(y), map g^{-1}(t) = eps t - eps c
        second = avg(g(z), g(y), eps, -eps * c)
        assert first + second == 2 * W(z - y), (eps, y, z, c)
        count += 1
    return count


def window_inequality_tests(trials=200, seed=2):
    """(sum w)^2 <= (M+H)(1 + (sum w^2 + 2E)/H), E = sum_d (P(d)-1)_+  (weighted window)."""
    import random
    rnd = random.Random(seed)
    cnt = 0
    for _ in range(trials):
        M = rnd.randint(5, 60)
        H = rnd.randint(1, M)
        w = [rnd.choice((0, 0, 1, F(1, 2), F(7, 10), F(3, 2))) for _ in range(M)]
        E = F(0)
        for dd in range(1, M):
            Pd = sum(w[x] * w[x + dd] for x in range(M - dd))
            E += max(Pd - 1, 0)
        S1 = sum(w)
        assert S1 ** 2 <= (M + H) * (1 + (sum(x * x for x in w) + 2 * E) / H)
        cnt += 1
    return cnt


def record_fraction(l, L):
    dd = A - l
    e = 3 * dd + l / 2
    z = 24 * dd + F(8, 3) * l + (2 + F(2, L)) * e
    return (dd + e / 8 + z / 1024) / L


ROWS = [  # b, L1, L, eta, gamma, c
    (107, 17 * 2 ** 24, 2 ** 17, "0.00107", "0.0094", "0.94"),
    (116, 17 * 2 ** 27, 31 * 2 ** 14, "0.00071", "0.0047", "0.935"),
    (136, 27 * 2 ** 33, 17 * 2 ** 19, "0.000213", "0.001065", "0.931"),
    (166, 27 * 2 ** 43, 9 * 2 ** 26, "0.0000298", "0.000141", "0.93"),
    (182, 17 * 2 ** 49, 11 * 2 ** 29, "0.0000112", "0.000049", "0.9299"),
    (226, 27 * 2 ** 63, 5 * 2 ** 39, "0.000000575", "0.0000026", "0.92985"),
]


def check_row(b, L1, L, eta, gamma, c):
    eta, gamma, c = F(eta), F(gamma), F(c)
    out = {}

    def need(label, cond):
        out[label] = bool(cond)

    m0 = 1 << b
    kappa = q + gamma
    N0 = -((-q.numerator * (1 << (2 * b))) // q.denominator)     # ceil(q 2^(2b))
    Mof = lambda N: (N * q.denominator) // q.numerator           # floor(N/q)
    need("M(N0) >= m0^2 (so m >= m0 for all N >= N0)", Mof(N0) >= m0 * m0)
    need("N0 - 1 gives M < m0^2 (cutoff sharp)", Mof(N0 - 1) < m0 * m0)
    need("binomial mode: N < (M+1) q < N+1 at N0", N0 < (Mof(N0) + 1) * q < N0 + 1)
    need("m0 >= 4096, kappa + 1/m0 <= 9/10", m0 >= 4096 and kappa + F(1, m0) <= F(9, 10))
    need("k/M <= 1/4096 (Lemma 6 universe)", F(9, 10 * m0) <= F(1, 4096))
    logm = log_up(m0)
    need("log m0 > 5", m0 > 149)  # e^5 < 149
    p = cbrt_up(24576 * 2 * logm / m0)
    need("p^3 = 24576 log M/m <= 1", p <= 1)
    inv_sm = 1 / sqrt_dn(m0)
    # first refinement
    f1 = F(12 * 193, L1)
    need("L1^2 <= 2 m0", L1 * L1 <= 2 * m0)
    need("kappa - f1 >= 43/50", kappa - f1 >= F(43, 50))
    need("n' = ceil(m) <= C m and |S| + n' <= 2m", 1 + F(1, m0) <= C and F(9, 10) + 1 + F(1, m0) <= 2)
    E1 = (32 * C * C / 3 * inv_sm + 2 * C * L1 * (F(601, m0) + 6 * inv_sm)
          + 96 * 18 * sqrt_up(F(L1, m0)) + F(400 * L1 ** 3 + 1, m0))
    need("E1 < xi^2", E1 < xi ** 2)
    # final refinement
    need("L >= 1024 and 1024 L^2 <= A m0", L >= 1024 and 1024 * L * L <= A * m0)
    need("f_0 < 3/L", record_fraction(F(0), L) < F(3, L))
    need("kappa - 3/L >= 17/20", kappa - F(3, L) >= F(17, 20))
    f = record_fraction(F(17, 20), L)
    J = 32 * L * L + 8 * L
    need("(16/15) C J <= 36 L^2", F(16, 15) * C * J <= 36 * L * L)
    # Lemma 7
    omega = A * (1 + 8 * 1024 * L ** 3) / m0
    need("0 < eta <= 1/32", 0 < eta <= F(1, 32))
    need("kappa - f >= q + eta", kappa - f >= q + eta)
    need("omega <= eta^2/4", omega <= eta * eta / 4)
    need("1 + eta/2 <= C", 1 + eta / 2 <= C)
    Rstar = 2 * delta / eta + rho
    need("128 R_* <= m0", 128 * Rstar <= m0)
    U0 = (1024 * C * C * F(J, 6 * L) + 24 * C * L * L) * inv_sm
    U1 = 2 * C * L * (1 + 300 * J) / m0
    U2 = 96 * 17 * sqrt_up(F(L, m0)) + (208 * 1024 * A * L ** 3 + C) / m0
    need("U0 + U1 + U2 < xi^2 (R = 1)", U0 + U1 + U2 < xi ** 2)
    werr = W0 * (U0 / sqrt_dn(F(6, 5)) + U1 + U2 * Rstar)
    need("W0 (U0/sqrt(6/5) + U1 + U2 R_*) < 2(1-rho) eta", werr < 2 * (1 - rho) * eta)
    # Section 6
    z = kappa - f - q * (1 + eta)
    need("z > 0", z > 0)
    rate = z * z / (2 * q * delta * (1 + eta)) if z > 0 else F(0)
    count = ((2 * p + F(1, m0)) * 2 * logm + f1 * (1 + log_up(F(L1, 12)))
             + f * (1 + log_up(A / f)) + (2 * logm + LN2_UP) / m0)
    need("log count < D_tail", count < rate)
    need("kappa^2 <= c^2 q", kappa * kappa <= c * c * q)
    info = dict(m0=m0, kappa=kappa, f=f, f1=f1, E1=E1, werr_ratio=werr / (2 * (1 - rho) * eta),
                count_ratio=count / rate if rate else None, U=U0 + U1 + U2,
                coef=sqrt_up(kappa * kappa / q))
    return out, info


# ---------------------------------------------------------------- Part B (Lemma 4)
U = 1 << 16                   # charge unit U_c
KSTAR = 192                   # row support |j - i| < k_*
DEPTH = 135
CAPLEN = 768                  # C_*
REACH = KSTAR + DEPTH         # 327
RADII = [0, 42, 78, 108, 132, 156, 192]
TABLE = [
    [2477, 2477, 1310, 1159, 591, 591, 245, 0],
    [3111, 848, 848, 357, 196, 94, 94, 0],
    [2015, 348, 185, 185, 185, 0, 0, 0],
    [1103, 614, 176, 176, 176, 109, 0, 0],
    [569, 569, 569, 563, 337, 140, 0, 0],
    [152, 152, 152, 152, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0],
]


def transfer_table():
    """4096 P(r, t) for 0 <= r < 192, 0 <= t <= 135, read off the NOTES text:
    depth knots 135j/7, bilinear in (r, depth), nearest integer with ties up,
    clipped to [0, floor(4096 d sum w (k-r)_+/(1024 k^2))]."""
    P = [[0] * (DEPTH + 1) for _ in range(KSTAR)]
    for r in range(KSTAR):
        ri = max(x for x in range(6) if RADII[x] <= r)
        lam = F(r - RADII[ri], RADII[ri + 1] - RADII[ri])
        for t in range(DEPTH + 1):
            u = F(7 * t, DEPTH)
            cj = min(math.floor(u), 6)
            mu = u - cj
            val = ((1 - lam) * ((1 - mu) * TABLE[ri][cj] + mu * TABLE[ri][cj + 1])
                   + lam * ((1 - mu) * TABLE[ri + 1][cj] + mu * TABLE[ri + 1][cj + 1]))
            rounded = math.floor(val + F(1, 2))
            P[r][t] = min(max(rounded, 0), math.floor(4096 * d * broadK(r)))
    return P


def lemma4_setup():
    import numpy as np
    P = transfer_table()
    H = [math.floor(4096 * d * K(r)) for r in range(KSTAR)]       # <= 4096 d K_r
    assert all(P[r][t] <= 4096 * d * broadK(r) <= 4096 * d * K(r) for r in range(KSTAR) for t in range(DEPTH + 1))
    offs = np.arange(1 - KSTAR, KSTAR)
    Hrow = np.array([H[abs(o)] for o in offs], dtype=np.int64)
    Ptab = np.array(P, dtype=np.int64)
    Kf = np.array([float(K(o)) for o in offs])
    return dict(P=P, Ptab=Ptab, Hrow=Hrow, offs=offs, Kf=Kf)


def shift_reps(n):
    """Image centers s0 to test: all of [0, n] if n <= 2*REACH, else the near
    ends 0..REACH and n-REACH+1..n; s0 = REACH stands for every interior s0."""
    if n <= 2 * REACH:
        return list(range(n + 1))
    return list(range(REACH + 1)) + list(range(n - REACH + 1, n + 1))


def lemma4_partner(n, S, reps):
    """partner[s, o] = 4096 P(r, depth(s0+o)) if s0+o in [0, n], else -H_r
    (absent partner: the weight becomes 2 d K_r).  Exact integers."""
    import numpy as np
    offs = S["offs"]
    tgt = np.array(reps)[:, None] + offs[None, :]
    inside = (tgt >= 0) & (tgt <= n)
    dep = np.clip(np.minimum(tgt, n - tgt), 0, DEPTH)
    rad = np.abs(offs)[None, :].repeat(len(reps), 0)
    val = S["Ptab"][rad, dep]
    return np.where(inside, val, -S["Hrow"][None, :])


def own_tent_sums(Cm):
    """S_k(j) = sum_x C_x (k-|j-x|)_+ for each window k, exact int64."""
    import numpy as np
    B, L = Cm.shape
    pad = KSTAR + 1
    Cp = np.zeros((B, L + 2 * pad), dtype=np.int64)
    Cp[:, pad:pad + L] = Cm
    P1 = np.zeros((B, Cp.shape[1] + 1), dtype=np.int64)
    np.cumsum(Cp, axis=1, out=P1[:, 1:])
    P2 = np.zeros((B, P1.shape[1] + 1), dtype=np.int64)
    np.cumsum(P1, axis=1, out=P2[:, 1:])
    jj = np.arange(L) + pad
    out = {}
    for k, _ in WINDOWS:
        out[k] = P2[:, jj + k + 1] - 2 * P2[:, jj + 1] + P2[:, jj - k + 1]
    return out


def potential_floor(Cm):
    """p_j = sum_k floor(w_k S_k(j) / (1024 k^2)):  p_j <= U (Tc)_j < p_j + 5."""
    import numpy as np
    sums = own_tent_sums(Cm)
    p = np.zeros_like(Cm)
    for k, w in WINDOWS:
        p += (w * sums[k]) // (1024 * k * k)
    return p


def solve_trial(bvec, fixed, Kf, iters=60):
    """Own trial charges: projected gradient for min z.Kz - 2 g.z over z >= 0,
    g = b/U, with z = 1 forced on the cut bands.  Floats only propose c."""
    import numpy as np
    from scipy.signal import fftconvolve
    g = bvec / U
    z = np.ones_like(g)
    for _ in range(iters):
        Kz = fftconvolve(z, Kf[None, :], mode="same", axes=1)
        z = np.maximum(0.0, z + 1.5 * (g - Kz))
        z[fixed] = 1.0
    Cm = np.rint(z * U).astype(np.int64)
    Cm[fixed] = U
    return Cm


def certify_batch(n, items, S, partner, cache):
    """items: (i, lo, hi, cuts).  Returns a list of booleans (block certified)."""
    import numpy as np
    B = len(items)
    L = n + 1
    nodes = np.arange(L)
    low = np.zeros((B, L), dtype=np.int64)
    fixed = np.zeros((B, L), dtype=bool)
    Hrow = S["Hrow"]
    own_rows = []
    for t, (i, lo, hi, cuts) in enumerate(items):
        key = (lo, hi)
        if key not in cache:
            cache[key] = partner[lo:hi + 1].max(axis=0)
        worst = cache[key]
        own = S["Ptab"][np.abs(S["offs"]), min(i, n - i, DEPTH)]
        row = np.minimum(2 * Hrow, Hrow + own - worst)     # lower bound, 1/4096 units
        assert row.min() >= 0
        a, b = max(0, i - KSTAR + 1), min(n, i + KSTAR - 1)
        low[t, a:b + 1] = row[a - i + KSTAR - 1:b - i + KSTAR]
        for cut in cuts:
            assert KSTAR <= cut <= n - KSTAR and abs(cut - i) >= 2 * KSTAR
            fixed[t, cut - KSTAR:cut + KSTAR + 1] = True
    assert not np.any(low[fixed])             # the local row vanishes on the cut bands
    bvec = U - 8 * low                        # = U - floor(U low / 8192) >= U (1 - L_j/2)
    Cm = solve_trial(bvec.astype(float), fixed, S["Kf"])
    assert Cm.min() >= 0 and Cm.max() <= 8 * U
    p = potential_floor(Cm)
    cost = (287 * Cm * (p + 5) + 1024 * np.maximum(0, bvec - p) ** 2).sum(axis=1)
    limit = (287 * U * U * (1000 * n - 1000 * d * beta)) // 1000
    assert (1000 * d * beta).denominator == 1
    limit = (287 * U * U * (1000 * n - int(1000 * d * beta))) // 1000
    return [int(c) <= limit for c in cost], cost, limit


def centers_for(n):
    """(i, cuts) pairs checked at length n.  Base: n % 8 == 0, both arms <= C_*.
    Capped: the pair (n - C_*, C_*) at every length C_* <= n <= 2 C_*, cut halfway
    along each arm of length C_*."""
    out = []
    if n >= CAPLEN:
        i = n - CAPLEN
        cuts = [i + CAPLEN // 2] + ([i - CAPLEN // 2] if i == CAPLEN else [])
        out.append((i, tuple(cuts)))
    if n % 8 == 0 and n >= 288:
        for i in range(max(0, n - CAPLEN), n // 2 + 1):
            if n >= CAPLEN and i == n - CAPLEN:
                continue
            out.append((i, ()))
    return out


def lemma4_length(n, batch=192):
    import numpy as np
    S = lemma4_setup() if "_S" not in globals() else globals()["_S"]
    globals()["_S"] = S
    reps = shift_reps(n)
    partner = lemma4_partner(n, S, reps)
    cache = {}
    pending = [(i, 0, len(reps) - 1, cuts) for i, cuts in centers_for(n)]
    covered = {}
    blocks = fails = 0
    worst = None
    while pending:
        nxt = []
        for st in range(0, len(pending), batch):
            items = pending[st:st + batch]
            ok, cost, limit = certify_batch(n, items, S, partner, cache)
            for it, good, c in zip(items, ok, cost):
                i, lo, hi, cuts = it
                if good:
                    blocks += 1
                    covered[i] = covered.get(i, 0) + hi - lo + 1
                    r = F(int(c), limit)
                    if worst is None or r > worst[0]:
                        worst = (r, i, reps[lo], reps[hi])
                elif lo < hi:
                    mid = (lo + hi) // 2
                    nxt += [(i, lo, mid, cuts), (i, mid + 1, hi, cuts)]
                else:
                    fails += 1
        pending = nxt
    cents = centers_for(n)
    cases = sum(covered.values())
    full = fails == 0 and all(covered.get(i, 0) == len(reps) for i, _ in cents)
    nbase = sum(1 for _, cu in cents if not cu) + (1 if (n % 8 == 0 and n >= CAPLEN) else 0)
    return dict(n=n, centers=len(cents), base_pairs=nbase if n % 8 == 0 else 0,
                capped=1 if n >= CAPLEN else 0, cases=cases, blocks=blocks, fails=fails,
                full=full, worst=(float(worst[0]), worst[1], worst[2], worst[3]) if worst else None)


def lemma4_selftests(trials=6, seed=3):
    """Exact cross-checks of the integer pieces against direct sums."""
    import numpy as np
    import random
    rnd = random.Random(seed)
    for _ in range(trials):
        Lr = rnd.randint(1, 700)
        Cm = np.array([[rnd.randint(0, 5 * U) for _ in range(Lr)]], dtype=np.int64)
        sums = own_tent_sums(Cm)
        for k, _w in WINDOWS:
            tent = np.array([max(k - abs(o), 0) for o in range(1 - k, k)], dtype=np.int64)
            direct = np.convolve(Cm[0], tent)[k - 1:k - 1 + Lr]
            assert np.array_equal(direct, sums[k][0])
        p = potential_floor(Cm)[0]
        for j in rnd.sample(range(Lr), min(Lr, 5)):
            exact = sum(broadK(j - x) * int(Cm[0, x]) for x in range(max(0, j - 191), min(Lr, j + 192)))
            assert int(p[j]) <= exact < int(p[j]) + 5
    # transfer table: knots reproduce the displayed integers
    P = transfer_table()
    for ri, r in enumerate(RADII[:-1]):
        for cj in range(8):
            t = DEPTH * cj // 7
            if F(DEPTH * cj, 7) == t:
                assert P[r][t] == min(TABLE[ri][cj], math.floor(4096 * d * broadK(r)))
    return True


def run_lemma4(lengths, procs=4):
    from multiprocessing import Pool
    with Pool(procs) as pool:
        res = list(pool.imap_unordered(lemma4_length, lengths, chunksize=1))
    return sorted(res, key=lambda r: r["n"])


def main():
    allok = True
    print("Part A: constants, (2), Lemma 6, Lemma 7 / Section 6 rows")
    for k, v in global_checks().items():
        print(("PASS " if v else "FAIL ") + k)
        allok &= v
    print(f"PASS Section 2 phase pairing, exact, {phase_pairing_fixture(trials=120)} isometries")
    print(f"PASS weighted window inequality, {window_inequality_tests()} random weightings")
    for row in ROWS:
        out, info = check_row(*row)
        bad = [k for k, v in out.items() if not v]
        allok &= not bad
        print(f"row 2^{2 * row[0]}, c={row[5]}: {len(out) - len(bad)}/{len(out)} checks "
              f"{'HOLD' if not bad else 'FAIL ' + str(bad)}; width/allowance {float(info['werr_ratio']):.6f}, "
              f"log count/rate {float(info['count_ratio']):.6f}, sqrt(kappa^2/q) {float(info['coef']):.9f}")
    if "--lemma4" in sys.argv:
        mode = sys.argv[sys.argv.index("--lemma4") + 1]
        print("\nPart B: Lemma 4 integer certificate (own table, own charges)")
        print("PASS integer tent sums vs np.convolve, potentials vs Fraction, table knots:",
              lemma4_selftests())
        lengths = [n for n in range(288, 2 * CAPLEN + 1) if centers_for(n)]
        if mode == "sample":
            import random
            k = int(sys.argv[sys.argv.index("--lemma4") + 2])
            rnd = random.Random(int(sys.argv[sys.argv.index("--lemma4") + 3])
                                if len(sys.argv) > sys.argv.index("--lemma4") + 3 else 0)
            lengths = sorted(set(rnd.sample(lengths, k)) | {288, 768, 1536})
        res = run_lemma4(lengths)
        base = sum(r["base_pairs"] for r in res)
        capped = sum(r["capped"] for r in res)
        cases = sum(r["cases"] for r in res)
        blocks = sum(r["blocks"] for r in res)
        fails = sum(r["fails"] for r in res)
        full = all(r["full"] for r in res)
        worst = max((r["worst"] + (r["n"],) for r in res if r["worst"]), key=lambda t: t[0])
        want_base = sum(1 for lft in range(CAPLEN + 1) for rgt in range(lft, CAPLEN + 1)
                        if lft + rgt >= 288 and (lft + rgt) % 8 == 0)
        print(f"lengths {len(res)}: {base:,} reflected arm pairs (of {want_base:,} in total), "
              f"{capped} capped centers with cuts")
        print(f"{cases:,} center/shift cases in {blocks:,} certified blocks; "
              f"uncertified singletons {fails}; every center fully covered: {full}")
        print(f"largest cost/limit {worst[0]:.9f} at n={worst[4]}, i={worst[1]}, s0 in [{worst[2]},{worst[3]}]")
        allok &= full and fails == 0
        if mode == "all":
            allok &= base == want_base and capped == CAPLEN + 1
    print("\nALL CHECKS PASS" if allok else "\nSOME CHECK FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
