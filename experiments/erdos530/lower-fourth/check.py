"""Exact checks for experiments/erdos530/lower-fourth/NOTES.md.

Run from the repository root:  python3 -ISB experiments/erdos530/lower-fourth/check.py
"""

import random
from decimal import Decimal, getcontext
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, gcd

getcontext().prec = 40
PASSES = []


def ok(label):
    PASSES.append(label)
    print("PASS", label)


def G(r):
    """Occupation surplus: 1{r>0} = r - C(r,2) + G(r)."""
    return 0 if r == 0 else Fr((r - 1) * (r - 2), 2)


# 1. Lemma 1 (truncated surplus bounds) on random exact laws.
def check_lemma1():
    rng = random.Random(530)
    laws = 0
    for _ in range(4000):
        n = rng.randint(3, 14)
        w = [rng.randint(0, 9) * rng.randint(0, 1) for _ in range(n + 1)]
        if sum(w) == 0:
            continue
        total = sum(w)
        p = [Fr(x, total) for x in w]
        mu = sum(r * p[r] for r in range(n + 1))
        V = sum(comb(r, 2) * p[r] for r in range(n + 1))
        EG = sum(G(r) * p[r] for r in range(n + 1))
        occ = 1 - p[0]
        assert occ == mu - V + EG
        for K in range(3, n + 1):
            TK = sum(comb(r, 3) * p[r] for r in range(K + 1))
            FK = sum(comb(r, 4) * p[r] for r in range(K + 1))
            head = sum(G(r) * p[r] for r in range(3, K + 1))
            assert EG >= head >= 3 * TK / K
            if TK > 0:
                assert head >= 3 * TK * TK / (3 * TK + 4 * FK)
            # heavy-cell triple mass and its fourth-moment control
            HK = sum(comb(r, 3) * p[r] for r in range(K + 1, n + 1))
            FF = sum(comb(r, 4) * p[r] for r in range(n + 1))
            if K >= 3:
                assert HK * (K - 2) <= 4 * FF
        laws += 1
    ok(f"Lemma 1 bounds and occupation identity on {laws} random exact laws")


# 2. Triple formula (1) of lower-beyond: the row-collapse bound h^2/(L-1)
#    is attained with equality at L = 3 when 2h <= 1.
def triple_probability(left_gap, right_gap, width):
    d = gcd(left_gap, right_gap)
    x = width * (left_gap // d)
    y = width * (right_gap // d)
    s, t = x % 1, y % 1
    if s + t <= 1:
        corr = s * t * (1 - s - t)
    else:
        corr = -(1 - s) * (1 - t) * (s + t - 1)
    return width**3 * (1 + corr / (x * y * (x + y)))


def check_collapse():
    count = 0
    for m in range(1, 60):
        h = Fr(1, 2 * m)
        assert triple_probability(1, 1, h) == h * h / 2
        # any triple inside a window of span s <= L-1 has P >= h^2/(L-1)
        for L in range(3, 12):
            if (L - 1) * h > 1:
                continue
            for a, b, c in combinations(range(L), 3):
                assert triple_probability(b - a, c - b, h) >= h * h / (L - 1)
                count += 1
    ok(f"collapse bound h^2/(L-1) below exact triple probabilities ({count} cases; equality at L=3)")


# 3. Additive energy of the rows family (accepted formula e(L)(2k^2-k)).
def rows(k):
    L, N = k**3, k**4
    B = N**3
    return [B**i + j for i in range(1, k + 1) for j in range(L)], L, N, B


def energy(A):
    cnt = {}
    for a in A:
        for b in A:
            cnt[a + b] = cnt.get(a + b, 0) + 1
    return sum(v * v for v in cnt.values())


def check_energy():
    for k in (2, 3):
        A, L, N, B = rows(k)
        assert energy(A) == (2 * L**3 + L) // 3 * (2 * k * k - k)
    ok("rows-family energy E(A) = e(L)(2k^2-k) by brute force at k = 2, 3")


# 4. Interval triple sum S(L) = sum over triples in [L] of 1/q.
def phi_table(n):
    ph = list(range(n + 1))
    for p in range(2, n + 1):
        if ph[p] == p:
            for q in range(p, n + 1, p):
                ph[q] -= ph[q] // p
    return ph


def S_formula(L):
    ph = phi_table(L)
    total = Fr(0)
    for q in range(2, L):
        J = (L - 1) // q
        # sum_{j=1}^{J} (L - j q) = J L - q J (J + 1) / 2
        total += Fr(ph[q], q) * (J * L - q * J * (J + 1) // 2)
    return total


def S_brute(L):
    total = Fr(0)
    for a, b, c in combinations(range(L), 3):
        total += Fr(gcd(b - a, c - b), c - a)
    return total


def check_interval_sum():
    for L in range(3, 41):
        s = S_formula(L)
        assert s == S_brute(L)
        H = sum(Fr(1, q) for q in range(2, L))
        assert s <= L * L * H
    ok("S(L) divisor formula = brute force and S(L) <= L^2 (H_{L-1}-1), 3 <= L <= 40")


# 5. Certified F > T/4 and vanishing Jensen gain on the rows family.
def check_rows_ratio():
    rows_out = []
    first = None
    for k in range(2, 31):
        L, N = k**3, k**4
        B = N**3
        m = -(-3 * N // 4)
        h = Fr(1, 2 * m)
        hp = h + Fr(2 * L, B)
        SL = S_formula(L)
        T_up = comb(N, 3) * hp**3 + k * comb(L, 3) * h**3 + k * h * h * SL
        F_low = k * comb(L, 4) * h * h / (L - 1)
        if first is None and F_low > T_up / 4:
            first = k
        assert F_low > T_up / 4, k
        gain_up = 3 * T_up * T_up / (4 * F_low)
        rows_out.append((k, float(T_up), float(F_low), float(gain_up)))
    assert first is not None
    for k, t, f, g in rows_out:
        if k in (2, 3, first, 10, 20, 30):
            print(f"   k={k:2d} N={k**4:6d}: T <= {t:.5f}, F >= {f:.4f}, Jensen gain 3T^2/(3T+4F) <= {g:.5f}")
    assert rows_out[-1][3] < 0.002
    ok(f"rows family: certified F > T/4 at every 2 <= k <= 30 (first k = {first}); Jensen gain bound falls to {rows_out[-1][3]:.5f} at k = 30")
    return first


# 5b. Lemma 2 on random finite joint laws of n hit indicators.
def check_lemma2():
    rng = random.Random(9601)
    spaces = 0
    for _ in range(600):
        n = rng.randint(4, 8)
        outcomes = []
        for _ in range(rng.randint(1, 12)):
            if rng.random() < 0.3:
                hits = frozenset(range(n)) if rng.random() < 0.5 else frozenset(rng.sample(range(n), rng.randint(3, n)))
            else:
                hits = frozenset(i for i in range(n) if rng.random() < 0.35)
            outcomes.append((Fr(rng.randint(1, 9)), hits))
        total = sum(w for w, _ in outcomes)
        outcomes = [(w / total, s) for w, s in outcomes]
        triples = list(combinations(range(n), 3))
        P = {t: sum((w for w, s in outcomes if set(t) <= s), Fr(0)) for t in triples}
        D = {t: sum((sum((w for w, s in outcomes if set(t) <= s and d in s), Fr(0))
                     for d in range(n) if d not in t), Fr(0)) for t in triples}
        for K in range(3, n + 1):
            H = sum((w * comb(len(s), 3) for w, s in outcomes if len(s) > K), Fr(0))
            TK = sum((w * comb(len(s), 3) for w, s in outcomes if len(s) <= K), Fr(0))
            assert H <= sum(min(P[t], D[t] / (K - 2)) for t in triples)
            assert TK >= sum(max(Fr(0), P[t] - D[t] / (K - 2)) for t in triples)
        assert 4 * sum(w * comb(len(s), 4) for w, s in outcomes) == sum(D.values())
        spaces += 1
    ok(f"Lemma 2 (per-triple Markov) and sum D = 4F on {spaces} random finite joint laws")


# 5c. Certified truncated triple mass on the rows family (Corollary 3).
def check_rows_truncated():
    s3 = Decimal(3).sqrt()
    gains = []
    for k in (3, 10, 30, 100):
        L, N = k**3, k**4
        B = N**3
        m = -(-3 * N // 4)
        h = Fr(1, 2 * m)
        eps = Fr(L, B)
        best = None
        for K in range(3, 9):
            per = (h - 2 * eps) ** 3 - (N - 3) * (h + 2 * eps) ** 4 / (K - 2)
            TK = comb(k, 3) * L**3 * max(Fr(0), per)
            gain = 3 * TK / K
            if best is None or gain > best[1]:
                best = (K, gain, TK)
        K, gain, TK = best
        coeff = float(s3 / 2) * float(gain)
        print(f"   k={k:3d}: best K={K}, T_K >= {float(TK):.5f}, E G >= 3T_K/K >= {float(gain):.5f}, coefficient gain >= {coeff:.5f}")
        gains.append(gain)
        if k >= 10:
            assert K == 4
    assert gains == sorted(gains) and gains[-1] > Fr(235, 10000)
    lam = Fr(2, 3)
    limit = Fr(3, 4) * (lam**3 / 6) * (1 - lam / 2)
    assert limit == Fr(2, 81)
    ok(f"rows family: certified E G >= 3T_4/4 -> (3/4)(lambda^3/6)(1-lambda/2) = 2/81 = {float(limit):.5f}")


# 6. Constants.
def check_constants():
    s3 = Decimal(3).sqrt()
    c0 = 2 / (3 * s3)
    cond = 349 * s3 / 1458
    lam = Decimal(2) / 3
    e = (-lam).exp()
    g = 1 - e - lam + lam * lam / 2
    p3 = e * lam**3 / 6
    poisson_coeff = s3 / 2 * (1 - e)
    T_lim = lam**3 / 6
    assert abs(c0 - Decimal("0.384900179459750509673")) < Decimal("1e-20")
    assert abs(cond - Decimal("0.4145992673810")) < Decimal("1e-12")
    assert abs(g - Decimal("0.0421384365229")) < Decimal("1e-12")
    assert abs(poisson_coeff - Decimal("0.4213931359643")) < Decimal("1e-12")
    assert abs(p3 - Decimal("0.0253539318040")) < Decimal("1e-12")
    print(f"   c0 = {c0:.10f}, conditional 349*sqrt3/1458 = {cond:.10f}")
    print(f"   Poisson(2/3): E G = {g:.10f}, Pr(R=3) = {p3:.10f}, (sqrt3/2)(1-e^-2/3) = {poisson_coeff:.10f}, lambda^3/6 = {T_lim:.10f}")
    # Lemma 1 gain from K = 3 cells only: E G >= Pr(R=3); 3 T_3 / 3 = Pr(R=3).
    gain3 = s3 / 2 * p3
    print(f"   gain from cells of size exactly 3 alone: (sqrt3/2) Pr(R=3) = {gain3:.10f}")
    ok("constants c0, 349*sqrt3/1458, Poisson surplus g(2/3)")


if __name__ == "__main__":
    check_lemma1()
    check_collapse()
    check_energy()
    check_interval_sum()
    check_rows_ratio()
    check_lemma2()
    check_rows_truncated()
    check_constants()
    print(f"ALL PASS ({len(PASSES)} checks)")
