"""Independent re-check of experiments/erdos530/upper-stability/NOTES.md.

Written from NOTES.md alone, without using check_constants.py.

Part A  constants of (1), (3), (4), the exceptional-set bound and the
        corollary, with exact rationals; every square root is replaced by
        a rational upper bound from an integer square root.
Part B  the same inequalities with the true floors L, h, k for admissible
        (tau, M), including tau = 33*2^-8020/64.
Part C  every exact identity and every parameter-free inequality of the
        proof, evaluated on explicit Sidon sets (exact rationals).

Part D  a sanity probe, not part of the proof: the weighted number of
        missing differences m/(h^2/M) for Ruzsa sets of size p-1 in
        [p(p-1)], to compare with the boundary constant 1/6.

Run from the repository root:
    python3 experiments/erdos530/upper-stability/verify_independent.py
"""

from fractions import Fraction as Q
from math import isqrt, log
import random

DIG = 40


def sqrt_up(x):
    """Rational r with r > sqrt(x), for rational x >= 0."""
    x = Q(x)
    s = 10**DIG
    n = (x.numerator * s * s) // x.denominator + 1
    return Q(isqrt(n) + 1, s)


def sqrt_dn(x):
    """Rational r with r <= sqrt(x)."""
    x = Q(x)
    s = 10**DIG
    return Q(isqrt((x.numerator * s * s) // x.denominator), s)


def ceil_q(x):
    return -((-x.numerator) // x.denominator)


def floor_q(x):
    return x.numerator // x.denominator


# ---------------------------------------------------------------- Part A

def part_a():
    out = []
    tmax = Q(1, 1001)
    c = Q(71, 50)
    assert (1000 + Q(1, 100)) * tmax < 1
    assert Q(2) + Q(1, 100) + Q(1, 500) < c * c
    out.append(("(71/50)^2 - 2.012", float(c * c - Q(2012, 1000))))

    # (3), worst case of each term separately
    rad = sqrt_up((Q(1, 10) + Q(1, 200 * 499)) / 499)
    rhs3 = (Q(1, 499) + Q(1, 6) + Q(1, 100 * 499)
            + c * Q(1001, 1000) * rad
            + Q(1, 6 * 1000**2) + Q(1, 200000 * 499**2))
    assert rhs3 < Q(189, 1000)
    out.append(("(3) upper bound", float(rhs3)))
    # same without the (harmless) factor 1/(1-tau)
    rhs3b = rhs3 - c * Q(1, 1000) * sqrt_dn((Q(1, 10) + Q(1, 200 * 499)) / 499)
    out.append(("(3) without 1/(1-tau), approx", float(rhs3b)))

    # (4)
    lhs4 = (1 - 2 * tmax) * (Q(1, 2) - Q(1, 100 * 499)) - c * sqrt_up(Q(1, 3 * 499))
    assert lhs4 > Q(4621, 10000)
    out.append(("(4) lower bound", float(lhs4)))

    a, beta = Q(462, 1000), Q(189, 1000)
    assert Q(4621, 10000) - Q(1, 10000) == a
    assert a * a > beta
    Kc = 1000 * beta * a / (a * a - beta)
    assert Kc < 3600
    out.append(("1000*beta*a/(a^2-beta)", float(Kc)))

    # fingerprint: p < 1 on the whole admissible range (floating point,
    # margin of two orders of magnitude).  p^3 <= 3240000 log M/(499 tau sqrt M);
    # log M / sqrt M decreases, so take sqrt M = 1e5/tau^2, then tau = 1/1001.
    t = 1 / 1001
    p3 = 3240000 * 2 * log(1e5 / t**2) * t**2 / (499 * t * 1e5)
    assert p3 < 0.01
    out.append(("sup of p^3 over admissible (tau, M), approx", p3))
    out.append(("explicit container exponent constant 4*(3240000/499)^(1/3)",
                4 * (3240000 / 499) ** (1 / 3)))

    # corollary
    d = Q(1, 2**8020)
    tau = Q(33, 64) * d
    B0 = Q(3600 * 33, 64)
    assert tau < tmax and 3600 * tau == B0 * d
    # case n <= (1 + d/4) sqrt M
    assert (1 + d / 4) * (1 - Q(63, 64) * d) < 1 - Q(47, 64) * d < 1 - tau
    # drop: 63/64 - 33/64 - 1/256 = 119/256 and 4000 * 119/256 > B0
    assert Q(63, 64) - Q(33, 64) - Q(1, 256) == Q(119, 256)
    assert 4000 * Q(119, 256) > B0
    out.append(("4000*119/256 - B0", float(4000 * Q(119, 256) - B0)))
    assert Q(1, 4) - Q(1, 256) > 0
    # transcript base: [4 (4000 e d)^(1/4000)]^4000 = 2^8000 * 4000 e d
    #                  < 2^8000 * 12000 * 2^-8020 <= 2^-6
    assert d < Q(1, 4000) < 1
    assert Q(2**8000) * 12000 * d <= Q(1, 2**6)
    out.append(("2^8000*12000*delta*2^6", float(Q(2**8000) * 12000 * d * 64)))
    # trimming
    cc = 1 - d / 128
    assert cc == 1 - Q(1, 2**8027)
    assert cc * cc * (1 - d - d * d) >= 1 - Q(65, 64) * d - d * d > (1 - tau) ** 2
    assert 1 - d - d * d > Q(1, 2)
    # the same two polynomial inequalities for every delta in (0, 1/128]:
    #   c^2 (1-d-d^2) - (1 - 65d/64 - d^2) = d^2/64 + d^2/2^14 + d^3(1/64 - 1/2^14) - d^4/2^14 >= 0
    #   (1 - 65d/64 - d^2) - (1 - 33d/64)^2 = d/64 - (1 + 1089/4096) d^2 > 0  iff  d < 64/5185
    assert Q(64, 5185) > Q(1, 128)
    return out


# ---------------------------------------------------------------- Part B

def part_b():
    rows = []
    c = Q(71, 50)
    taus = [Q(1, 1001), Q(1, 1500), Q(1, 10**4), Q(1, 10**9),
            Q(33, 64) / 2**8020]
    for tau in taus:
        Mmin = ceil_q(Q(10**10) / tau**4)
        for M in (Mmin, Mmin + 1, 3 * Mmin + 7, Mmin * 10**6 + 3):
            assert M * tau**4 >= 10**10          # sqrt M >= 1e5/tau^2
            # k = ceil((1-tau) sqrt M): least k with k^2 >= (1-tau)^2 M
            x = (1 - tau) ** 2 * M
            k = isqrt(floor_q(x))
            while Q(k * k) < x:
                k += 1
            assert Q((k - 1) ** 2) < x <= k * k and k * k <= M
            L = floor_q(tau * M / 100)
            h = floor_q(500 * tau * M)
            q = Q(h, M)
            assert tau * M >= 10**4 and L >= tau * M / 200 and h >= 1000
            assert 499 * tau <= q <= 500 * tau and 2 * h + L < M
            assert Q(L, h) <= Q(1, 100 * 499)
            # variance
            v = 1 - Q(k * k, M + L - 1) + Q(k, L)
            assert v < c * c * tau
            rho = Q(k, M + L - 1)
            assert rho * rho * M >= (1 - 2 * tau) ** 2 and rho <= Q(k, M)
            assert 0 <= 1 - Q(k * k, M) <= 2 * tau
            # (3) with the true parameters
            rad = sqrt_up(tau / q * (Q(1, 10) + Q(L, 2 * h)))
            rhs3 = (tau / q + Q(1, 6) + Q(L, h) + c * rad / (1 - tau)
                    + Q(1, 6 * h * h) + Q(k * M, 2 * h * h))
            assert rhs3 < Q(189, 1000)
            # (4) with the true parameters
            lhs4 = (1 - 2 * tau) * (Q(1, 2) - Q(L, h)) - c * sqrt_up(tau / (3 * q))
            assert lhs4 > Q(4621, 10000)
            rows.append((float(tau) if tau > Q(1, 10**300) else 0.0,
                         M.bit_length(), float(v / tau), float(rhs3), float(lhs4)))
    return rows


# ---------------------------------------------------------------- Part C

def is_sidon(S):
    seen = set()
    S = sorted(S)
    for i, a in enumerate(S):
        for b in S[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def ruzsa(p):
    g = next(g for g in range(2, p)
             if len({pow(g, i, p) for i in range(1, p)}) == p - 1)
    S = sorted(i + (p - 1) * ((i - pow(g, i, p)) % p) for i in range(1, p))
    return S, p * (p - 1)


def erdos_turan(p):
    return sorted(2 * p * i + (i * i) % p + 1 for i in range(p)), 2 * p * p


def mian_chowla(M):
    S, sums = [], set()
    for x in range(1, M + 1):
        new = {x + a for a in S} | {2 * x}
        if not (new & sums):
            S.append(x)
            sums |= new
    return S, M


def window_counts(S, M, w):
    """dict t -> |S cap [t, t+w-1]| for t in [2-w, M]."""
    ind = [0] * (M + w + 2)
    for a in S:
        ind[a] = 1
    pre = [0] * (M + w + 3)
    for i in range(1, M + w + 2):
        pre[i] = pre[i - 1] + ind[i]

    def cnt(lo, hi):
        lo = max(lo, 1)
        hi = min(hi, M)
        return pre[hi] - pre[lo - 1] if hi >= lo else 0
    return {t: cnt(t, t + w - 1) for t in range(2 - w, M + 1)}


def check_set(S, M, L, h, rng, stats):
    assert is_sidon(S) and all(1 <= a <= M for a in S)
    assert 2 * h + L < M and L >= 1 and h >= 2
    Sset = set(S)
    k = len(S)
    D = {a - b for a in S for b in S if a > b}
    assert len(D) == k * (k - 1) // 2          # unique nonzero differences

    # moment identities for w = L and w = h
    for w in (L, h):
        s = window_counts(S, M, w)
        assert len(s) == M + w - 1
        assert sum(s.values()) == w * k
        assert sum(x * x for x in s.values()) == \
            w * k + 2 * sum(w - d for d in D if d < w)
        assert sum(x * x for x in s.values()) <= w * k + w * w
    u = window_counts(S, M, L)
    s = window_counts(S, M, h)
    rho = Q(k, M + L - 1)
    V = sum((x - L * rho) ** 2 for x in u.values())
    assert V <= L * L * (1 - Q(k * k, M + L - 1)) + L * k
    sV = sqrt_up(V)

    # overlap profile
    g = {t: Q(min(t + h - 1, M) - max(t, 1) + 1, h) for t in s}
    assert sum(1 for t in g if g[t] == 1) == M - h + 1
    assert sum(x * x for x in g.values()) == M - Q(h, 3) + Q(1, 3 * h)
    P = sum((1 - g[t]) * s[t] for t in s)

    def W(j):
        if j <= 0:
            j = 1
        return Q((h - j) * (h - j + 1), 2 * h) if j < h else Q(0)
    phi = lambda a: M + 1 - a
    assert P == sum(W(a) + W(phi(a)) for a in S)
    assert all(W(j) >= W(j + 1) for j in range(-L - 2, M + 2))

    v = {t: W(t) + W(M + 2 - L - t) for t in u}
    for a in S:
        for t in range(a - L + 1, a + 1):
            assert t in v and W(a) + W(phi(a)) <= v[t]
    assert all(W(t) == 0 or W(M + 2 - L - t) == 0 for t in v)     # disjoint
    assert sum(W(t) for t in range(1, h)) == Q(h * h - 1, 6)
    assert sum(W(t) ** 2 for t in range(1, h)) <= Q(h**3, 20)
    sv, sv2 = sum(v.values()), sum(x * x for x in v.values())
    assert sv <= Q(h * h, 3) + L * h and sv2 <= Q(h**3, 10) + Q(L * h * h, 2)
    vu = sum(v[t] * u[t] for t in u)
    assert P <= vu / L
    assert (vu / L - rho * sv) ** 2 <= V * sv2 / (L * L)          # (1), true V
    Pb = Q(k, M) * (Q(h * h, 3) + L * h) + sV * sqrt_up(Q(h**3, 10) + Q(L * h * h, 2)) / L
    assert P <= Pb                                                  # (2), true V

    # missing differences
    q = Q(h, M)
    ss = sum(x * x for x in s.values())
    assert ss >= Q((h * k) ** 2, M) * (1 + q / 3 - Q(1, 3 * h * M) - 2 * P / (h * k))
    m = sum(1 - Q(d, h) for d in range(1, h) if d not in D)
    assert 2 * h * m == h * k + h * (h - 1) - ss
    # chain leading to (3), with the true sqrt(V)/L in place of (71/50) sqrt(tau)
    bound3 = (Q(M, 2 * h) * (1 - Q(k * k, M)) + Q(k * k, 6 * M)
              + Q(k * k, M) * Q(L, h)
              + Q(k, h * h) * sV * sqrt_up(Q(h**3, 10) + Q(L * h * h, 2)) / L
              + Q(1, 6 * h * h) + Q(k * M, 2 * h * h))
    assert m / Q(h * h, M) <= bound3
    # the same bound by direct substitution of P <= Pb into the two displays;
    # the difference is exactly the two terms dropped in the written-out form
    Pb_same = Q(k, M) * (Q(h * h, 3) + L * h) \
        + sV * sqrt_up(Q(h**3, 10) + Q(L * h * h, 2)) / L
    direct = (Q(k, 2) + Q(h - 1, 2)
              - Q(h * k * k, 2 * M) * (1 + q / 3 - Q(1, 3 * h * M)
                                       - 2 * Pb_same / (h * k))) / Q(h * h, M)
    assert m / Q(h * h, M) <= direct
    assert bound3 - direct == Q(M, 2 * h * h) + (1 - Q(k * k, M)) / (6 * h * h)
    stats.append(("m/(h^2/M)", float(m / Q(h * h, M)), "bound", float(bound3)))

    # tent weights and F_x
    half = (M + 1) // 2
    F = {}
    wsum = sum(1 - Q(j, h) for j in range(L, h))
    wsq = sum((1 - Q(j, h)) ** 2 for j in range(L, h))
    assert wsum >= Q(h, 2) - L and wsq <= Q(h, 3)
    assert sum((1 - Q(j, h)) ** 2 for j in range(1, h)) == Q((h - 1) * (2 * h - 1), 6 * h)
    Flow = rho * wsum - sV * sqrt_up(wsq) / L
    worst = None
    for x in range(1, half + 1):
        F[x] = sum(1 - Q(a - x, h) for a in S if 1 <= a - x < h)
        tent = Q(0)
        for j in range(L, h):
            t = x + j - L + 1
            assert 2 - L <= t <= M and x + j <= M
            tent += (1 - Q(j, h)) * u[t]
        assert tent / L <= F[x]
        assert F[x] >= Flow
        r = F[x] - Flow
        worst = r if worst is None else min(worst, r)
    stats.append(("min over x of F_x - lower bound", float(worst)))

    # R(x)
    R = {}
    for a in S:
        for b in S:
            for c in S:
                R[a + b - c] = R.get(a + b - c, 0) + 1
    Sr = sorted(phi(a) for a in S)
    Rr = {}
    for a in Sr:
        for b in Sr:
            for c in Sr:
                Rr[a + b - c] = Rr.get(a + b - c, 0) + 1
    assert all(Rr.get(phi(x), 0) == R.get(x, 0) for x in range(1, M + 1))

    # mixed moment, for several choices of B in the left half minus S
    left = [x for x in range(1, half + 1) if x not in Sset]
    lowR = sorted(left, key=lambda x: R.get(x, 0))
    Bs = [lowR[:n] for n in (1, 5, 20, 60)] + \
         [rng.sample(left, n) for n in (3, 15, 40, 100) if n <= len(left)]
    for B in Bs:
        b = len(B)
        f = {}
        for x in B:
            for a in S:
                if 1 <= a - x < h:
                    f[a - x] = f.get(a - x, 0) + 1
        allw = sum((1 - Q(d, h)) * n for d, n in f.items())
        assert allw == sum(F[x] for x in B)
        onD = sum(n for d, n in f.items() if d in D)
        assert onD <= sum(R.get(x, 0) for x in B)
        T = sum((1 - Q(d, h)) * n for d, n in f.items() if d not in D)
        assert T >= sum(F[x] for x in B) - sum(R.get(x, 0) for x in B)
        T2 = sum((1 - Q(d, h)) * n * n for d, n in f.items() if d not in D)
        assert T2 <= T + b * (b - 1)
        assert T * T <= m * T2 <= m * (T + b * (b - 1))

    # violation families, degree two, disjoint subfamilies, containers
    out = [x for x in range(1, M + 1) if x not in Sset]
    for x in rng.sample(out, min(150, len(out))):
        fam = set()
        cnt = 0
        for a in S:
            for b2 in S:
                c2 = a + b2 - x
                if c2 in Sset:
                    cnt += 1
                    assert c2 != a and c2 != b2
                    e = frozenset((a, b2, c2))
                    assert len(e) in (2, 3)
                    assert not is_sidon(sorted(e | {x}))
                    fam.add(e)
        assert cnt == R.get(x, 0) and 27 * len(fam) >= cnt
        deg = {}
        for e in fam:
            for z in e:
                deg[z] = deg.get(z, 0) + 1
        assert max(deg.values(), default=0) <= 2
        used, match = set(), 0
        for e in sorted(fam, key=sorted):
            if not (e & used):
                used |= e
                match += 1
        assert 6 * match >= len(fam) and 162 * match >= cnt
    U = set(rng.sample(S, max(3, k // 3)))
    C = [x for x in range(1, M + 1) if is_sidon(sorted(U | {x}))]
    assert Sset <= set(C)
    return k


def part_c():
    rng = random.Random(530)
    stats = []
    cases = []
    for p in (31, 47):
        S, M = ruzsa(p)
        cases.append(("Ruzsa p=%d" % p, S, M))
        cases.append(("Ruzsa p=%d minus 3 random points" % p,
                      sorted(rng.sample(S, len(S) - 3)), M))
    S, M = erdos_turan(23)
    cases.append(("Erdos-Turan p=23", S, M))
    S, M = mian_chowla(1500)
    cases.append(("Mian-Chowla greedy", S, M))
    lines = []
    for name, S, M in cases:
        for (L, h) in ((max(1, M // 300), M // 8), (max(2, M // 100), M // 3),
                       (1, M // 20), (M // 40, M // 5)):
            if 2 * h + L >= M:
                continue
            st = []
            k = check_set(S, M, L, h, rng, st)
            lines.append((name, M, k, L, h, st))
    return lines


def part_d():
    rows = []
    for p in (211, 499):
        S, M = ruzsa(p)
        k = len(S)
        D = {a - b for i, a in enumerate(S) for b in S[:i]}
        assert len(D) == k * (k - 1) // 2
        for frac in (20, 5, 3):
            h = M // frac
            m = Q(sum(h - d for d in range(1, h) if d not in D), h)
            rows.append((p, M, k, h, float(m * M / (h * h))))
    return rows


if __name__ == "__main__":
    print("Part A: constants")
    for name, val in part_a():
        print("  %-62s %.10g" % (name, val))
    print("Part B: true floors (tau, bits of M, V/(L^2 tau) bound, (3) rhs, (4) lhs)")
    for row in part_b():
        print("  tau=%-12.6g bits(M)=%-7d %.6f  %.6f  %.6f" % row)
    print("Part C: identities and inequalities on explicit Sidon sets")
    for name, M, k, L, h, st in part_c():
        print("  %-36s M=%d k=%d L=%d h=%d" % (name, M, k, L, h))
        for item in st:
            print("     ", *item)
    print("Part D: sanity probe (no assertion): m/(h^2/M) for Ruzsa sets")
    for row in part_d():
        print("  p=%d M=%d k=%d h=%d  m/(h^2/M)=%.4f" % row)
    print("All independent checks passed.")
