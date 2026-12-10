#!/usr/bin/env python3
"""Independent exact re-check of Theorem 1 in upper-slope-threshold/NOTES.md.

Written from the NOTES text only; it does not import or read check.py.
Every decision uses fractions.Fraction.  Square roots, cube roots and
logarithms are replaced by dyadic enclosures at PREC bits, always rounded
in the direction that makes the tested inequality harder.

For each row it recomputes m0 from the cutoff, the first-pass margin, the
59 intervals of Section 4 (record fraction (4), Lemma 6 conditions (5)),
the counting bound (6), the target (7), and kappa^2 <= c^2 q.  The eta and
kappa are chosen as in NOTES section 5 (enclosed maximum plus 1/m0), and
then every strict inequality is re-tested directly with those values.

Usage: python3 -B verify_rows.py [--coefficient C]   (C: test that c too
on the 2^1536 row's levels and cutoff)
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

# constants of the NOTES
beta = F(243, 1000)
rho = F(1, 160)
delta = F(31099, 256000)
q = F(224901, 256000)
W0 = F(9410, 93)
A = F(19, 10)
C = F(33, 32)
assert delta == (beta - rho ** 2) / 2 and q == 1 - delta

# global facts used in the proofs (not row dependent)
GLOBAL = {
    "Lemma 3 Cauchy-Schwarz: (q-1/1024)^2 > (1+1/13-q^2/2+1/4096)(1+9/80)":
        (q - F(1, 1024)) ** 2 > (1 + F(1, 13) - q * q / 2 + F(1, 4096)) * (1 + F(9, 80)),
    "first-pass progression constant 39*2^3 < 18^2": 39 * 8 < 18 ** 2,
    "final progression constant 39*A^3 < 17^2": 39 * A ** 3 < 17 ** 2,
    "rounding room C-1-rho >= 1/64 (n <= Cm/R)": C - 1 - rho >= F(1, 64),
    "q > 1/2 (second derivative bound)": q > F(1, 2),
    "Bernoulli exponent (1+delta)q = 1-delta^2": (1 + delta) * q == 1 - delta ** 2,
}

ROWS = [
    ("47/50", F(47, 50), 242, 25 * 2 ** 28, 33 * 2 ** 15),
    ("15/16", F(15, 16), 316, 7 * 2 ** 41, 3 * 2 ** 26),
    ("0.937378481", F(937378481, 10 ** 9), "2^342", 55 * 2 ** 42, 37 * 2 ** 25),
    ("0.9373", F(9373, 10 ** 4), 420, 35 * 2 ** 55, 17 * 2 ** 34),
    ("0.93729373", F(93729373, 10 ** 8), 650, 25 * 2 ** 92, 19 * 2 ** 57),
    ("0.937293727307516", F(937293727307516, 10 ** 15), 1024, 25 * 2 ** 153, 13 * 2 ** 95),
    ("0.937293727307507377", F(937293727307507377, 10 ** 18), 1536, 2 ** 245, 2 ** 150),
]


def interval_points():
    pts = [F(7, 8)] + [1 + F(i, 64) for i in range(58)] + [A]
    assert all(a < b for a, b in zip(pts, pts[1:]))
    return list(zip(pts, pts[1:]))


def record_fraction(l, L):
    d = A - l
    e = 3 * d + l / 2
    z = 24 * d + F(8, 3) * l + (2 + F(2, L)) * e
    return (d + e / 8 + z / 1024) / L


def check_row(name, c, cut, L1, L):
    out = {}
    ok = True

    def need(label, cond):
        nonlocal ok
        out[label] = bool(cond)
        ok = ok and bool(cond)

    # host cutoff and m0
    if isinstance(cut, int):
        B = cut
        assert B % 2 == 0
        m0 = 1 << (B // 2)
        N0 = -((-q.numerator * (1 << B)) // q.denominator)  # ceil(q 2^B)
        M_of = lambda N: (N * q.denominator) // q.numerator  # floor(N/q)
        need("M(N0) >= m0^2", M_of(N0) >= m0 * m0)
        need("M(N0-1) < m0^2 (cutoff is sharp for this m0)", M_of(N0 - 1) < m0 * m0)
        cut_text = f"ceil(q*2^{B})"
    else:
        N0 = 1 << 342
        Mmin = (N0 * q.denominator) // q.numerator
        m0 = math.isqrt(Mmin)
        need("m0 = isqrt(floor(2^342/q)) so M >= m0^2", m0 * m0 <= Mmin < (m0 + 1) ** 2)
        cut_text = "2^342"
    need("M <= 2N (host inside [2N])", 2 * q >= 1)

    inv_sm = 1 / sqrt_dn(m0)            # >= 1/sqrt(m0)
    logM = 2 * log_up(m0)               # >= log M at M = m0^2
    need("m0 >= 4096 and 9/(10 m0) <= 1/4096", m0 >= 4096 and F(9, 10 * m0) <= F(1, 4096))
    need("log m0 > 4 (cost (6) decreases in m)", m0 >= 55)
    p = cbrt_up(24576 * logM / m0)
    need("p <= 1 (Lemma 3)", p <= 1)
    need("L1^2 <= 2 m0", L1 * L1 <= 2 * m0)
    need("1024 L^2 <= A m0", 1024 * L * L <= A * m0)
    need("L >= 1024", L >= 1024)
    J = 32 * L * L + 8 * L
    need("(16/15) C J <= 36 L^2 (heavy-map hypothesis)", F(16, 15) * C * J <= 36 * L * L)
    f0 = record_fraction(F(0), L)
    need("f_0 < 3/L and q - 3/L >= 7/8", f0 < F(3, L) and q - F(3, L) >= F(7, 8))

    # first pass
    f1 = F(12 * 105, L1)
    E1 = W0 * (32 * C ** 2 / 3 * inv_sm
               + 2 * C * L1 * (F(601, m0) + 6 * inv_sm)
               + 96 * 18 * sqrt_up(F(L1, m0))
               + F(400 * L1 ** 3 + 1, m0))
    needs = [("first pass", 1 - beta / 2 + f1 + E1 / 2)]
    cost1 = f1 * (1 + log_up(F(L1, 12)))
    tail_const = (logM + LN2_UP + log_up(59)) / m0
    lemma3_cost = (2 * p + F(1, m0)) * logM

    a1 = 2 * W0 * C * L * (1 + 300 * J) / m0
    a0 = W0 * inv_sm * (1024 * C ** 2 * F(J, 6 * L) + 24 * C * L * L)
    a2 = W0 * (96 * 17 * sqrt_up(F(L, m0)) + F(208 * 1024, 1) * A * L ** 3 / m0 + C / m0)
    omega = A * (1 + 8 * 1024 * L ** 3) / m0

    ivals = interval_points()
    need("59 intervals", len(ivals) == 59)
    rows = []
    for (l, h) in ivals:
        fl = record_fraction(l, L)
        if h <= 1:
            eta = F(0)
            lem6 = True
        else:
            r = max(F(1), q / (h - 1) - rho)
            a = up(a0 / sqrt_dn(r) + a1 + rho * a2)
            root = (a + sqrt_up(a * a + 16 * (1 - rho) * delta * a2)) / (4 * (1 - rho))
            eta = up(max(2 * sqrt_up(omega), root)) + F(1, m0)
            Rstar = 2 * delta / eta + rho
            lem6 = (0 < eta <= F(1, 32) and omega <= eta * eta / 4 and 64 * Rstar <= m0
                    and a0 / sqrt_dn(r) + a1 + a2 * Rstar < 2 * (1 - rho) * eta)
        need(f"Lemma 6 conditions (5) on [{l},{h}]", lem6)
        K = up(lemma3_cost + cost1 + fl * (1 + log_up(A / fl)) + tail_const)
        t_range = q + eta + fl
        t_tail = q * (1 + eta) + fl + sqrt_up(2 * q * delta * (1 + eta) * K)
        needs.append((f"range [{l},{h}]", t_range))
        needs.append((f"tail [{l},{h}]", t_tail))
        rows.append((l, h, fl, eta, K))

    binding = max(needs, key=lambda t: t[1])
    kappa = binding[1] + F(1, m0)

    # re-test every strict inequality with the chosen kappa
    need("first-pass contradiction E1 < 2(kappa-f1)-2+beta", E1 < 2 * (kappa - f1) - 2 + beta)
    worst_rate_ratio = None
    for (l, h, fl, eta, K) in rows:
        z = kappa - fl - q * (1 + eta)
        need(f"kappa - f_l >= q + eta on [{l},{h}]", kappa - fl >= q + eta)
        rate = z * z / (2 * q * delta * (1 + eta)) if z > 0 else F(0)
        need(f"z > 0 and K_l < rate on [{l},{h}]", z > 0 and K < rate)
        ratio = K / rate if rate > 0 else None
        if ratio is not None and (worst_rate_ratio is None or ratio > worst_rate_ratio[0]):
            worst_rate_ratio = (ratio, l, h)
    need("q < kappa <= 9/10 - 1/m0", q < kappa <= F(9, 10) - F(1, m0))
    need("kappa^2 <= c^2 q", kappa * kappa <= c * c * q)
    # how close is c to the best coefficient for these levels
    slack = c * c * q - kappa * kappa
    return ok, out, dict(m0=m0, cut=cut_text, kappa=kappa, binding=binding[0],
                         eta_max=max(r[3] for r in rows), slack=slack,
                         worst=worst_rate_ratio, f1=f1, E1=E1, p=p)


def fmt(x, n=15):
    x = F(x)
    s = "-" if x < 0 else ""
    x = abs(x)
    ip = x.numerator // x.denominator
    fr = (x - ip) * 10 ** n
    return f"{s}{ip}.{int(fr):0{n}d}"


def sci(x):
    x = F(x)
    if x == 0:
        return "0"
    e = math.floor(math.log10(abs(x.numerator)) - math.log10(x.denominator))
    return f"{float(x / F(10) ** e):.4f}e{e:+d}"


def lemma3_bruteforce(trials=300, seed=530):
    """Exhaustive small checks of the two combinatorial claims in Lemma 3's proof:
    (i) for every x in [M], [1-x, M-x] contains >= |D| - k/2 members of D+-;
    (ii) for x != y outside I, |(I-x) cap (I-y)| <= 1 (minus D+- only shrinks it);
    (iii) every vertex lies in at most 4 triples a'+b' = c'+x for fixed x not in I."""
    import random
    rnd = random.Random(seed)
    cases = 0
    for _ in range(trials):
        M = rnd.randint(8, 70)
        order = list(range(1, M + 1))
        rnd.shuffle(order)
        I, sums = [], set()
        for a in order:  # greedy random Sidon set (doubles included)
            new = {a + b for b in I} | {2 * a}
            if new & sums or len(new) != len(I) + 1:
                continue
            I.append(a)
            sums |= new
        I.sort()
        k = len(I)
        D = {b - a for a in I for b in I if b > a}
        assert len(D) == k * (k - 1) // 2
        Dpm = D | {-d for d in D}
        Iset = set(I)
        for x in range(1, M + 1):
            cnt = sum(1 for d in Dpm if 1 - x <= d <= M - x)
            assert 2 * cnt >= 2 * len(D) - k, (I, x)
            cases += 1
            if x in Iset:
                continue
            occ = {}
            for a1 in I:
                if a1 - x in Dpm:
                    for b1 in I:
                        c1 = a1 + b1 - x
                        if c1 in Iset and c1 != b1:
                            for v in {a1, b1, c1}:
                                occ[v] = occ.get(v, 0) + 1
            assert all(t <= 4 for t in occ.values()), (I, x)
        outs = [x for x in range(1, M + 1) if x not in Iset]
        for i, x in enumerate(outs):
            Tx = {a - x for a in I}
            for y in outs[i + 1:]:
                assert len(Tx & {a - y for a in I}) <= 1
    return cases


def search(c, jmax=200):
    """Corollary 2 progression of NOTES section 6: b = 128 + 32 j, m0 = 2^b,
    L1 = 2^floor((b-32)/3), L = 2^(floor((b + floor(log2 b))/5) - 5).
    Returns the first b at which every check of check_row passes."""
    for j in range(jmax):
        b = 128 + 32 * j
        L1 = 1 << ((b - 32) // 3)
        L = 1 << ((b + (b.bit_length() - 1)) // 5 - 5)
        ok, out, info = check_row(str(c), c, 2 * b, L1, L)
        if ok:
            return b, L1, L, info
    return None


def main():
    if "--search" in sys.argv:
        c = F(sys.argv[sys.argv.index("--search") + 1])
        res = search(c)
        if res is None:
            print("no b found")
            return 1
        b, L1, L, info = res
        print(f"c={c}: first passing row N >= ceil(q 2^{2 * b}), L1=2^{L1.bit_length() - 1}, "
              f"L=2^{L.bit_length() - 1}, kappa={fmt(info['kappa'], 24)}")
        return 0
    extra = None
    if "--coefficient" in sys.argv:
        extra = F(sys.argv[sys.argv.index("--coefficient") + 1])
    allok = True
    for k, v in GLOBAL.items():
        print(("PASS " if v else "FAIL ") + k)
        allok &= v
    print(f"PASS Lemma 3 brute force on random Sidon sets: {lemma3_bruteforce()} (I, x) cases")
    rows = list(ROWS)
    if extra is not None:
        rows.append((f"{extra} (extra, 2^1536 levels)", extra, 1536, 2 ** 245, 2 ** 150))
    for (name, c, cut, L1, L) in rows:
        ok, out, info = check_row(name, c, cut, L1, L)
        allok &= ok
        bad = [k for k, v in out.items() if not v]
        print(f"\nrow c={name}: N0={info['cut']}, m0 bits={info['m0'].bit_length()}, "
              f"checks {sum(out.values())}/{len(out)} pass -> {'HOLDS' if ok else 'FAILS'}")
        for k in bad:
            print("   FAIL", k)
        print(f"   kappa = {fmt(info['kappa'], 24)}  (binding: {info['binding']})")
        print(f"   c^2 q - kappa^2 = {sci(info['slack'])};  sqrt(kappa^2/q) ~ "
              f"{fmt(sqrt_up(info['kappa'] ** 2 / q), 22)}")
        print(f"   f1 = {sci(info['f1'])}, E1 = {sci(info['E1'])}, p = {sci(info['p'])}, "
              f"max eta = {sci(info['eta_max'])}")
        w = info["worst"]
        print(f"   largest K_l/rate = {sci(w[0])} on [{w[1]},{w[2]}]")
    print("\nALL ROWS HOLD" if allok else "\nSOME CHECK FAILED")
    return 0 if allok else 1


if __name__ == "__main__":
    sys.exit(main())
