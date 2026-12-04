"""Independent check of experiments/erdos530/upper-threshold-k7/NOTES.md (t-a377bc6928).

Written from the notes alone; it does not import check.py or any other checker.
All proof comparisons use Fractions and outward-rounded dyadic intervals for log,
square roots and higher roots; floats only propose tilts and split points.

Run: python3 -B verify_k7.py   (Python 3.8+, stdlib only)
"""

import math
import sys
from fractions import Fraction as Q

P = 700                      # dyadic precision 2^-P for logs
ONE = 1 << P


# ---------- outward-rounded primitives ----------

def _atanh_series(t_num, t_den, J=330):
    """Bounds (lo, hi) in units 2^-P for 2*atanh(t) = 2*sum t^(2j+1)/(2j+1), 0 <= t <= 0.34."""
    tl = (t_num << P) // t_den                     # floor(t*2^P)
    th = -((-t_num << P) // t_den)                 # ceil(t*2^P)
    tl2, th2 = (tl * tl) >> P, -((-th * th) >> P)
    lo = hi = 0
    pl, ph = tl, th
    for j in range(J):
        lo += pl // (2 * j + 1)
        hi += -(-ph // (2 * j + 1))
        pl = (pl * tl2) >> P
        ph = -((-ph * th2) >> P)
    hi += 3 * ph + 1                               # tail <= t^(2J+1)/(1-t^2) * (1/(2J+1)) < 3*ph
    return 2 * lo, 2 * hi


LN2 = _atanh_series(1, 3)


def ln_iv(x):
    """Fraction bounds lo <= ln(x) <= hi for rational x > 0."""
    x = Q(x)
    assert x > 0
    e = x.numerator.bit_length() - x.denominator.bit_length()
    z = x / Q(2) ** e
    while z >= 2:
        z /= 2
        e += 1
    while z < 1:
        z *= 2
        e -= 1
    t = (z - 1) / (z + 1)                          # 0 <= t < 1/3
    lo, hi = _atanh_series(t.numerator, t.denominator)
    if e >= 0:
        lo, hi = lo + e * LN2[0], hi + e * LN2[1]
    else:
        lo, hi = lo + e * LN2[1], hi + e * LN2[0]
    return Q(lo, ONE), Q(hi, ONE)


def ln_lo(x):
    return ln_iv(x)[0]


def ln_hi(x):
    return ln_iv(x)[1]


def iroot(n, k):
    """floor(n^(1/k)) for integer n >= 0."""
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        y = ((k - 1) * x + n // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > n:
        x -= 1
    while (x + 1) ** k <= n:
        x += 1
    return x


def root_iv(x, k, bits=300):
    """Fraction bounds for x^(1/k), x >= 0 rational."""
    x = Q(x)
    sc = 1 << (k * bits)
    n = x.numerator * sc // x.denominator
    r = iroot(n, k)
    lo = Q(r, 1 << bits)
    hi = Q(r + 1, 1 << bits)
    # n <= x*sc < n+1, so r^k <= x*sc < (r+1)^k
    assert lo ** k <= x < hi ** k
    return lo, hi


# ---------- parameters, as stated in NOTES.md ----------

R = 32
KAPPA = Q(31, 32)
XI = Q(1, 2 ** 74)
MASS = Q(1, 10 ** 5)                  # mass-loss budget, A = 31 - 1e-5
R_CUT, V_MISS = Q(7, 25), Q(1, 1000)  # §1 of upper-threshold
O0 = Q(124, R) + V_MISS               # initial outsiders
S = Q(7999, 1000)
W0_FINAL = Q(7, 10) / 5 + Q(3, 10) * 24
W0_MID = Q(3, 32) + Q(1, 4)
LAM0 = Q(4, 10 ** 6)
LAMS = Q(7, 96 * R)
PASSES = [  # D, T, V, h, beta, t, C_*
    (10 ** 12, 10 ** 26, 10 ** 40, Q(100), Q(114, 100), Q(9, 8), 6),
    (10 ** 12, 10 ** 26, 10 ** 40, Q(100), Q(51, 100), Q(1, 2), 6),
    (10 ** 12, 10 ** 26, 10 ** 40, Q(1000), Q(26, 100), S / R, 2),
]


def first_N(q):
    """Least N with floor(N/q) >= 2^512."""
    target = 2 ** 512
    N = math.ceil(target * q)          # floor(N/q) >= target iff N >= target*q
    while (N - 1) * q.denominator // q.numerator >= target:
        N -= 1
    while N * q.denominator // q.numerator < target:
        N += 1
    return N


def lemma2_rate_lo(q, y, alpha, n, rec):
    d = 1 - q
    A = d + q * y
    B = d * d + (1 - d * d) * y
    assert A * A > B > A > 0
    return ((KAPPA - rec) * ln_lo(y) - alpha * ln_hi(A * A / B) - n * ln_hi(B / A))


def tilt(q, alpha, n, rec):
    d = 1 - q
    al, nn, k = float(alpha), float(n), float(KAPPA - rec)

    def f(t):
        y = 1 + t
        A, B = d + q * y, d * d + (1 - d * d) * y
        return k * math.log1p(t) - al * math.log(float(A * A / B)) - nn * math.log(float(B / A))
    lo, hi = 1e-10, 0.3
    for _ in range(300):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(a) < f(b):
            lo = a
        else:
            hi = b
    return 1 + Q(round(lo * 1e15), 10 ** 15)


def check_row(den, out):
    gamma = Q(den - 1, den)
    q = (KAPPA / gamma) ** 2
    assert Q(1, 2) < q < 1
    # Proposition 2
    a_low = 1 + (S - 1) / R
    prop2 = q * q + q * (1 - q) * a_low - KAPPA
    assert prop2 > 0
    out(f"{den-1}/{den}: q = {float(q):.9f}; Prop. 2 margin q^2+q(1-q)(1+6.999/32)-31/32 = {float(prop2):.6f} > 0")

    N = first_N(q)
    M = N * q.denominator // q.numerator
    Mprev = (N - 1) * q.denominator // q.numerator
    assert M >= 2 ** 512 > Mprev and N < 2 ** 512
    assert N <= M <= 2 * N and q * M <= N
    # Lemma 4 mode condition N < (M+1) q <= N + q < N + 1
    assert N < (M + 1) * q <= N + q
    out(f"  N0 = {N}")
    out(f"  N0 < 2^512; floor(N0/q) >= 2^512 > floor((N0-1)/q), so m >= 2^256 holds at N0 and fails at N0-1")

    m_lo, m_hi = root_iv(M, 2)
    m_lo = max(m_lo, Q(2) ** 256)              # exact: sqrt(M) >= 2^256
    sqm_lo = root_iv(m_lo, 2)[0]
    assert m_lo >= 10 ** 14 * R * R and 1 / m_lo <= XI
    m32_lo = root_iv(M, 64)[0]                 # lower bound for m^(1/32) = M^(1/64)
    inv32 = 1 / m32_lo                         # upper bound for m^(-1/32)

    # §1 of upper-threshold: H0
    p3 = Q(201, 100) * R * ln_hi(4 * m_hi / V_MISS) / (R_CUT * m_lo)
    p = root_iv(p3, 3)[1]
    assert p < Q(1, 1000)
    pi = Q(97, 100) * p
    H0 = pi * (1 + ln_hi(m_hi / pi))
    count = H0
    parts = {"H0": H0}

    outs = O0
    resid = []
    for i, (D, T, V, h, beta, t, Cs) in enumerate(PASSES):
        P2 = 2 * D
        assert D >= 3 and T > P2 and V > 2 * T
        d = Q(D + P2, T) + Q(3 * T + (P2 + 3) * (D + P2), V)
        assert d < 1
        cp = (Q(1, D) + d) / (1 - d)
        cm = (Q(1, D) + Q(P2, T) + Q(2 * T + (P2 + 3) * P2, V)) / (1 - d)
        assert h * h > 2 * beta
        theta = 2 * (beta * h / (h * h - 2 * beta)) ** 2
        O = t + theta + XI
        assert O < beta and O < outs
        f = cp * outs - cm * O
        assert 0 < f < KAPPA
        assert R * f < MASS                        # seed mass >= 31 - 1e-5, no padding
        # C_* >= sqrt(2 beta) + beta sqrt(1 + beta)
        assert root_iv(2 * beta, 2)[1] + beta * root_iv(1 + beta, 2)[1] <= Cs
        bm = (4 * h * beta * D + Cs) / sqm_lo + beta * (17 * D + 2 * V + 12 * T + 2) / m_lo
        if i == 0:
            r = 2 + 1 / m_lo + bm - (KAPPA - f) * (t + KAPPA - f)            # (6)
        elif i == 1:
            r = R * R * W0_MID * (1 / m_lo + bm) - Q(172, 1000)               # (7), Delta_2 = 0
        else:
            assert t * R == S and S <= R * t                                  # s <= R|B|/m
            r = R * R * W0_FINAL * (1 / m_lo + 2 * bm) - Q(15, 1000)          # (8'), Delta_3 = 0
        resid.append(r)
        assert r < 0
        # transcript count of the pass: w (1 + log(1/rho))
        w = cp * outs
        n_i = KAPPA + outs + XI
        rho = w / n_i
        assert 0 < rho < 1
        term = w * (1 + ln_hi(1 / rho))
        count += term
        parts[f"pass{i+1}"] = term
        outs = O
    a = KAPPA + outs + XI
    assert a < 2                                    # Theorem 5 needs |C| <= 2m
    thm5 = 24 * inv32 ** 5 * (1 + Q(5, 16) * ln_hi(m_hi))
    sizes = 4 * ln_hi(M + 1) / m_lo                 # (M+1)^3 size tuples and Pr{|Omega|=N} >= 1/(M+1)
    count += thm5 + sizes
    parts["thm5"] = thm5
    parts["sizes"] = sizes
    rec = 64 * inv32 ** 5                           # f_m = 64 m^(-5/32)
    amax = 1 + 52 * inv32 ** 4                      # 1 + 52 m^(-1/8)
    out(f"  a = kappa + O_3 + xi < {float(a):.9f}; residuals (6),(7),(8') = "
        + ", ".join(f"{float(x):.4e}" for x in resid))
    out("  normalised log count <= " + f"{float(count):.4e}  ("
        + ", ".join(f"{k} {float(v):.3e}" for k, v in parts.items()) + ")")

    # graph classes
    rates = []
    y1 = tilt(q, 1 - LAMS, a, rec)
    r1 = lemma2_rate_lo(q, y1, 1 - LAMS, a, rec)
    n3 = min(a, 1 + 96 * LAM0)
    y3 = tilt(q, amax, n3, rec)
    r3 = lemma2_rate_lo(q, y3, amax, n3, rec)
    assert r1 > count and r3 > count
    # class 2: alpha/m in [1-hi, 1-lo], n <= min(a, 1+96 hi) by (7) at lambda = hi <= 1/100
    assert LAMS <= Q(1, 100) and LAM0 < LAMS
    pieces, worst2 = [], None
    stack = [(LAM0, LAMS)]
    while stack:
        lo, hi = stack.pop()
        al, nn = 1 - lo, min(a, 1 + 96 * hi)
        y = tilt(q, al, nn, rec)
        r = lemma2_rate_lo(q, y, al, nn, rec)
        if r > count:
            pieces.append((lo, hi))
            worst2 = r if worst2 is None else min(worst2, r)
        else:
            assert hi - lo > Q(1, 10 ** 12), (lo, hi)
            mid = Q(round(float((lo + hi) / 2) * 1e15), 10 ** 15)
            if not lo < mid < hi:
                mid = (lo + hi) / 2
            stack += [(mid, hi), (lo, mid)]
    pieces.sort()
    assert pieces[0][0] == LAM0 and pieces[-1][1] == LAMS
    assert all(pieces[j][1] == pieces[j + 1][0] for j in range(len(pieces) - 1))
    out(f"  class 1 (alpha <= (1-lambda*)m, n <= a): y = {float(y1):.10f}, rate >= {float(r1):.4e}")
    out(f"  class 3 (alpha >= (1-lambda0)m): y = {float(y3):.10f}, rate >= {float(r3):.4e}")
    out(f"  class 2: [lambda0, lambda*] covered by {len(pieces)} pieces, min rate >= {float(worst2):.4e}")
    worst = min(r1, r3, worst2)
    out(f"  (11'): count {float(count):.4e} < min rate {float(worst):.4e}: OK")
    # final comparison k-1 < kappa m <= kappa sqrt(N/q) = gamma sqrt(N)
    assert q * gamma ** 2 == KAPPA ** 2
    return N, resid, count, worst


def main():
    lines = []

    def out(s):
        print(s, flush=True)
        lines.append(s)
    for den in (78, 80):
        check_row(den, out)
    out("ALL CHECKS PASSED")


if __name__ == "__main__":
    sys.exit(main())
