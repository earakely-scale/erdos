"""Independent exact check of the constants in NOTES.md (deletion constant, Erdős #530).

Written for the verification task t-8eb59e0c1d; it does not import check.py.
Everything is integer or Fraction arithmetic; square roots are bracketed by
integer square roots.  It does NOT recompute the 3,201 uniform window cases
used in (12) -- that is a separate script (see VERIFY.md).

    python3 -B experiments/erdos530/upper-deletion-constant/verify_constants.py
"""
import itertools
import random
from fractions import Fraction as F
from math import comb, isqrt

LOG2_HI = F(7, 10)          # log 2 < 7/10, checked below
P = 10**40                  # precision of the square-root brackets


def sqrt_bracket(x):
    """Rationals lo <= sqrt(x) <= hi for a nonnegative Fraction x."""
    n = isqrt(x.numerator * P * P // x.denominator)
    lo, hi = F(n, P), F(n + 1, P)
    assert lo * lo <= x < hi * hi
    return lo, hi


def prop2():
    K = F("35.9")
    lo, hi = sqrt_bracket(8 * K * K + 1)
    d_lo, d_hi = 2 / (2 * K + 1 + hi), 2 / (2 * K + 1 + lo)
    quad = lambda d: K * (K - 1) * d * d + (2 * K + 1) * d - 1
    assert quad(d_lo) <= 0 <= quad(d_hi) and 0 < d_lo <= d_hi < F(1, 2)
    # ratio (1+(K-1)d) / ((1+Kd) sqrt(1-d)) bracketed factor by factor
    r_lo = (1 + (K - 1) * d_lo) / ((1 + K * d_hi) * sqrt_bracket(1 - d_lo)[1])
    r_hi = (1 + (K - 1) * d_hi) / ((1 + K * d_lo) * sqrt_bracket(1 - d_hi)[0])
    s_lo, s_hi = 1 - r_hi, 1 - r_lo
    assert F("0.00238672") < s_lo <= s_hi < F("0.00238673")
    # ceiling for the fixed width 1+b at sigma = 1/135
    sig = F(1, 135)
    b = K * sig
    lo, hi = sqrt_bracket(1 - sig / (1 - b))
    c_lo, c_hi = 1 - (1 - sig) / lo, 1 - (1 - sig) / hi
    assert F("0.00236114") < c_lo <= c_hi < F("0.00236115") < F(1, 422)
    assert sig < 1 - 2 * b
    # limit K s_K -> 3/2 - sqrt 2 : numerical trend only
    vals = []
    for Kb in (10**3, 10**5, 10**7):
        Kb = F(Kb)
        lo, hi = sqrt_bracket(8 * Kb * Kb + 1)
        d = 2 / (2 * Kb + 1 + lo)
        vals.append(float(Kb * (1 - (1 + (Kb - 1) * d) / ((1 + Kb * d) * sqrt_bracket(1 - d)[0]))))
    s2lo, s2hi = sqrt_bracket(F(2))
    lim = float(F(3, 2) - s2lo)
    assert abs(vals[-1] - lim) < 1e-6 and abs(vals[0] - lim) > abs(vals[1] - lim) > abs(vals[2] - lim)
    # the earlier choices K delta = 2/5, sigma = 12 delta/17 give g = delta/85
    dl = F(2, 5) / K
    assert dl - (1 + K * dl) * (12 * dl / 17) == dl / 85
    print(f"Prop 2: s_K at K=35.9 in ({float(s_lo):.10f}, {float(s_hi):.10f}); "
          f"fixed-width ceiling in ({float(c_lo):.10f}, {float(c_hi):.10f}) < 1/422; "
          f"K s_K at K=1e3,1e5,1e7: {vals}, 3/2-sqrt2={lim:.8f}")


def lemma3():
    """Witness sum  sum_v (tau(H) - tau(H-v)) <= 2 tau(H)  for all graphs on <= 6
    vertices, and E tau(G_q) >= q^2 tau(G) at rational q, exactly."""
    count = 0
    for n in range(1, 7):
        pairs = list(itertools.combinations(range(n), 2))
        sub_bits = [[v for v in range(n) if s >> v & 1] for s in range(1 << n)]
        for code in range(1 << len(pairs)):
            adj = [0] * n
            for k, (u, v) in enumerate(pairs):
                if code >> k & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            indep = [all(not (adj[v] & s) for v in sub_bits[s]) for s in range(1 << n)]
            # alpha of every induced subgraph
            alpha = [0] * (1 << n)
            for s in range(1 << n):
                best = 0
                t = s
                while True:                       # all subsets t of s
                    if indep[t]:
                        c = bin(t).count("1")
                        if c > best:
                            best = c
                    if t == 0:
                        break
                    t = (t - 1) & s
                alpha[s] = best
            tau = lambda s: bin(s).count("1") - alpha[s]
            full = (1 << n) - 1
            drops = sum(tau(full) - tau(full & ~(1 << v)) for v in range(n))
            assert 0 <= drops <= 2 * tau(full)
            if n <= 5 or code % 97 == 0:
                for q in (F(1, 7), F(1, 2), F(9, 10), F(99, 100)):
                    T = sum(q**bin(s).count("1") * (1 - q)**(n - bin(s).count("1")) * tau(s)
                            for s in range(1 << n))
                    assert T >= q * q * tau(full)
                    m_edges = bin(code).count("1")
                    if all(bin(a).count("1") <= 1 for a in adj):      # matching: equality
                        assert T == q * q * m_edges == q * q * tau(full)
            count += 1
    print(f"Lemma 3: witness-sum inequality on all {count} labelled graphs with <= 6 vertices; "
          f"E tau(G_q) >= q^2 tau(G) at 4 rational q (all graphs <= 5 vertices, sample at 6), "
          f"equality on matchings")


def lemma4(rng):
    # e - 2 < 1 :  sum_{k>=2} 1/k! <= 1/2 + 1/6 + (1/24)/(1 - 1/5)
    assert F(1, 2) + F(1, 6) + F(1, 24) / (1 - F(1, 5)) < 1
    cases = 0
    for _ in range(400):
        N = rng.randrange(1, 60)
        q = F(rng.randrange(1, 200), 200)
        if q >= 1:
            continue
        M = N * q.denominator // q.numerator          # floor(N/q)
        assert N <= M and N < (M + 1) * q <= N + q
        pmf = [comb(M, j) * q**j * (1 - q)**(M - j) for j in range(M + 1)]
        assert pmf[N] == max(pmf) and pmf[N] >= F(1, M + 1)
        cases += 1
    print(f"Lemma 4: N is a mode of Bin(floor(N/q), q) and has probability >= 1/(M+1) in {cases} cases")


def log_facts():
    x = LOG2_HI
    assert 1 + x + x**2 / 2 + x**3 / 6 > 2          # exp(7/10) > 2
    assert F(3, 2)**8 < 2**5 and F(19, 16)**4 < 2


def section3():
    sig, K = F(1, 135), F("35.9")
    b = K * sig
    a = 1 + b
    delta, z = F("0.010072"), F("0.0000042")
    q = 1 - delta
    m0 = 2**181
    assert F(1, 2) < q < 1 and m0 * sig**2 >= 10**14 and a < 2
    # mean:  q^2 + q delta (1+b) = 1 - delta + q delta b
    assert q * q + q * delta * a == 1 - delta + q * delta * b
    em = F(104, 3 * 2**22) + F(64, 2**45)           # 181 = 8*22+5, (3/2)^8 < 2^5 ; 4*45 <= 181
    gap = delta * (1 - q * b) - sig
    assert em + z < gap
    assert 362 * LOG2_HI < 256 and 3240000 * 135 < 2**33 and 256**4 < 2**33 and 3 * 60 <= 181
    lhs = (F(1, 2**37) + F(256, m0)                 # B_m
           + 96 * 181 * LOG2_HI * F(16, 19 * 2**45)  # P_m/m, 181 = 4*45+1
           + 3 * 181 * LOG2_HI / m0)                # log(M+1)/m, M+1 <= m^3
    rhs = z * z / (4 * a * delta)
    assert lhs < rhs and z < 2 * a * delta
    assert (1 - sig)**2 < q * F(421, 422)**2
    best = 422
    while (1 - sig)**2 < q * (1 - F(1, best - 1))**2:
        best -= 1
    print(f"Section 3: e_m+z <= {float(em+z):.6e} < {float(gap):.6e}; union {float(lhs):.6e} < "
          f"{float(rhs):.6e}; (134/135)^2 < q (421/422)^2 holds, best 1/n from these parameters: 1/{best}")


def section4_numbers(rng):
    # exponent bookkeeping, as exact fractions
    e = F
    assert e(1) + 3 * e(5, 32) == e(47, 32) < e(7, 4)
    assert 2 + e(5, 32) == e(69, 32) and 1 + e(5, 32) == e(37, 32)
    assert (1 + e(69, 32)) / 2 == e(101, 64) < e(29, 16)
    assert (e(69, 32) + e(47, 32)) / 2 == e(29, 16) and e(37, 32) < e(29, 16) and e(47, 32) < e(29, 16)
    assert 16 + 24 == 40 and 2 + 4 + 6 * 40 == 246 and 4 + 2 * 246 == 496
    assert 2 * 496 < 32**2 and 16 * 100 == 40**2 and 8 * 32 == 16**2
    assert 32 + 24 * 16 + 5 * 8 + 80 + 32 == 568
    assert 4 * 246 * 100 <= 320**2
    assert 568 * 20 + 50 * 120 + 320 < 18000
    lam0 = F(4, 10**6)
    assert F(18000, 2**48) < 48 * F(1, 100) * 19 * lam0**2        # 256*3/16 = 48
    assert 256 * 3 == 16 * 48 and 256 * 5 == 32 * 40 and 256 * 17 == 32 * 136
    m0 = 2**256
    assert F(1, m0) + F(100, 2**136) <= F(1, 10**14) * lam0**2
    assert m0 * lam0**2 >= 10**14
    for lam in (lam0, F(1, 1000), F(1, 100)):
        assert (1 + lam / 10**10) * (1 + lam / 10**4) < 1 + lam / 10**3
        # 2h + sqrt(2h) ||f-kappa|| <= (2e-10 + 3e-5) lam,  h = 1e-10 lam
        h = lam / 10**10
        assert 2 * h * (2 - lam + F(1, 1000)) * lam <= (3 * lam / 10**5)**2
    # counting lemma (6): sum_{j<=H} C(J,j) <= exp(H(1+log(J/H))) on small cases, via
    # p^-H (1+p)^J with p = H/J
    for J in range(4, 40):
        for H in range(1, J // 2):
            p = F(H, J)
            assert sum(comb(J, j) for j in range(H + 1)) <= p**(-H) * (1 + p)**J
    # (8) and the energy identities on random sets
    cases = 0
    for _ in range(3000):
        Mx = rng.randrange(5, 40)
        A = sorted(rng.sample(range(1, Mx + 1), rng.randrange(2, min(Mx, 14) + 1)))
        As = set(A)
        r = {}
        for x in A:
            for y in A:
                if x > y:
                    r[x - y] = r.get(x - y, 0) + 1
        quads = sum(1 for w, x, y, zz in itertools.combinations(A, 4) if w + zz == x + y)
        assert sum(comb(v, 2) for v in r.values()) <= len(A) + 3 * quads           # (8)
        rp = {}
        for x in A:
            for y in A:
                rp[x + y] = rp.get(x + y, 0) + 1
        assert sum(v * v for v in rp.values()) == len(A)**2 + 2 * sum(v * v for v in r.values())
        hj = {}
        for x, y in itertools.combinations(A, 2):
            hj[x + y] = hj.get(x + y, 0) + 1
        assert sum(comb(v, 2) for v in hj.values()) == quads
        assert all(rp[j] <= 3 + 2 * max(0, hj.get(j, 0) - 1) for j in rp)
        # collisions: common signed displacements of x != x' number r_S(|x-x'|)
        outside = [x for x in range(1, Mx + 1) if x not in As]
        for x, xp in itertools.permutations(outside[:6], 2):
            common = sum(1 for d in range(-Mx, Mx + 1) if d and x + d in As and xp + d in As)
            assert common == r.get(abs(x - xp), 0)
        cases += 1
    print(f"Section 4: exponent and constant bookkeeping for (6), (9), (10), (11) and the final "
          f"contradiction; (8), the energy identity, sum C(h_j,2)=e and the collision count "
          f"on {cases} random sets")


def section4_structure(rng):
    """The deterministic inequalities behind (10), (11) and the signed window bound,
    in the exact form in which VERIFY.md derives them, on random small instances.
    The seed S is an arbitrary set (it need not be Sidon)."""
    def g(w):
        return min(j - 1 + F(w) / j for j in range(1, 40))

    cases10 = cases11 = casesw = 0
    for _ in range(1500):
        Mx = rng.randrange(6, 26)
        U = sorted(rng.sample(range(1, Mx + 1), rng.randrange(4, min(Mx, 12) + 1)))
        S = sorted(rng.sample(U, rng.randrange(1, len(U))))
        Ss, out = set(S), [x for x in U if x not in set(S)]
        rS = {}
        for a in S:
            for c in S:
                if a > c:
                    rS[a - c] = rS.get(a - c, 0) + 1
        RS = {x: sum(1 for a in S for b2 in S if a + b2 - x in Ss) for x in range(1, Mx + 1)}
        # ---- (10): graph on U with S independent
        edges = {frozenset(e) for e in itertools.combinations(U, 2)
                 if not (e[0] in Ss and e[1] in Ss) and rng.random() < 0.3}
        quads = [qd for qd in itertools.combinations(U, 4) if qd[0] + qd[3] == qd[1] + qd[2]]
        edge_free = sum(1 for qd in quads
                        if not any(frozenset(e) in edges for e in itertools.combinations(qd, 2)))
        rUp, rSp = {}, {}
        for a in U:
            for c in U:
                rUp[a + c] = rUp.get(a + c, 0) + 1
        for a in S:
            for c in S:
                rSp[a + c] = rSp.get(a + c, 0) + 1
        diag = sum(rUp.get(2 * a, 0) for a in U)
        cross = [(x, y) for x in out for y in S if frozenset((x, y)) in edges]
        diff_roles = 2 * sum(rS.get(abs(x - y), 0) for x, y in cross)
        sum_role = sum(rSp.get(x + y, 0) for x, y in cross)
        assert sum(RS[x] for x in out) <= diag + 24 * edge_free + diff_roles + sum_role
        cases10 += 1
        # ---- (11): signed count with tent weights, B disjoint from S
        Lp, Lm = rng.randrange(2, Mx + 3), rng.randrange(2, Mx + 3)
        cp, cm = F(rng.randrange(0, 60), 4), F(rng.randrange(0, 60), 4)
        wp = lambda d: cp * max(F(0), 1 - F(d, Lp))
        wm = lambda d: cm * max(F(0), 1 - F(d, Lm))
        gstar = max(g(cp), g(cm))
        free = [x for x in range(1, Mx + 1) if x not in Ss]
        B = sorted(rng.sample(free, rng.randrange(1, len(free) + 1)))
        Fsum = sum(g(wp(a - x)) if a > x else g(wm(x - a)) for x in B for a in S)
        Q0 = sum((wp(d) + wm(d)) * (1 - rS.get(d, 0)) for d in range(1, Mx + 3))
        excW = sum((wp(d) + wm(d)) * max(0, rS.get(d, 0) - 1) for d in range(1, Mx + 3))
        rB = {}
        for x in B:
            for y in B:
                if x > y:
                    rB[x - y] = rB.get(x - y, 0) + 1
        coll = 2 * sum(v * max(0, rS.get(d, 0) - 1) for d, v in rB.items())
        nb = len(B)
        assert Fsum <= gstar * sum(RS[x] for x in B) + nb * (nb - 1) + coll + Q0 + excW
        cases11 += 1
        # ---- window identity with multiplicities and the signed form of (2)
        if casesw < 400:
            h = F(rng.randrange(1, 3 * Mx), 2 * Mx)
            k = len(S)
            ys = [F(2 * a - 1, 2 * Mx) for a in S]
            pts = sorted(set([y - h for y in ys] + ys))
            integral = F(0)                       # int of (# points in [t, t+h])^2 dt
            for lo, hi in zip(pts, pts[1:]):
                mid = (lo + hi) / 2
                integral += (hi - lo) * sum(1 for y in ys if mid <= y <= mid + h)**2
            tent = lambda d: max(F(0), 1 - F(d) / (Mx * h))
            assert integral == k * h + 2 * h * sum(v * tent(d) for d, v in rS.items())
            int_u2 = integral / (k * k * h * h) * F(k * k, Mx)      # mu has atoms of mass 1/m
            lhs = F(1, Mx) * sum((1 - rS.get(d, 0)) * tent(d) for d in range(1, Mx + 1))
            assert lhs <= F(k, 2 * Mx) + h / 2 * (1 - int_u2)
            casesw += 1
    print(f"Section 4 structure: exact decomposition behind (10) on {cases10} graphs, behind (11) "
          f"on {cases11} seed/test pairs with random two-sided tents, window identity and "
          f"signed (2) on {casesw} sets")


def section5():
    lam0 = F(4, 10**6)
    m0 = 2**256
    assert 512 * LOG2_HI < 360 and 360**4 < 512**4 == 2**36
    # 1 + (5/16) log m0 <= 57 needs log 2 <= 7/10 (log m0 <= 179.2); the note's rounder
    # bound 2 log m0 < 360 alone would only give 57.25 (remark 1 of VERIFY.md)
    assert 1 + F(5, 16) * 256 * LOG2_HI <= 57 < 1 + F(5, 16) * 180
    assert 3 * 85 <= 256                             # m0^(-1/3) <= 2^-85
    fm = F(64, 2**40)                                # 64 m^(-5/32)
    assert F(52, 2**32) + fm < F(1, 10**7)
    for R, K, gap, z, cden in ((135, F("35.9"), F("0.0000135"), F("0.000009"), 270),
                               (100, F("37.5"), F("0.000020"), F("0.000011"), 200)):
        sig = F(1, R)
        b = K * sig
        delta = sig + gap
        q = 1 - delta
        assert F(1, 2) < q < 1 and 98 * delta < 1 and 1 + b < 2 and sig <= F(1, 100)
        assert m0 * sig**2 >= 10**14 and lam0 <= sig
        # case alpha < (1-sigma) m
        assert (1 - 2 * delta) * (1 - sig) + delta * (1 + b) == 1 - sig - delta * (1 - 2 * sig - b)
        assert delta * (1 - 2 * sig - b) > z + fm
        # case alpha >= (1-sigma) m : coefficient identity and the comparison
        lam = F(1, 12345)
        t = lam0 + F(52, 2**32)
        assert ((1 - 2 * delta) * (1 - lam + t) + delta * (1 + 96 * lam)
                <= 1 - delta - (1 - 98 * delta) * lam + t)
        assert lam0 + F(1, 10**7) + z < delta - sig
        assert z < 4 * delta
        assert 3240000 * R < 2**33
        lhs = F(1, 2**61) + F(360, m0) + F(24 * 57, 2**40) + F(540, m0)
        rhs = z * z / (8 * delta)
        assert lhs < rhs
        assert (1 - sig)**2 < q * (1 - F(1, cden))**2
        best = cden
        while (1 - sig)**2 < q * (1 - F(1, best - 1))**2:
            best -= 1
        # the K = 96 remark at one percent
        if R == 100:
            assert 1 + 96 * sig < 2 and 1 - 2 * sig - 96 * sig == F(2, 100)
            assert delta * F(2, 100) > z + fm
        print(f"Section 5, sigma=1/{R}: delta={delta}; means below 1-sigma-z; union "
              f"{float(lhs):.6e} < {float(rhs):.6e}; final comparison holds for 1/{cden}, "
              f"best 1/n from these parameters: 1/{best}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions are required")
    rng = random.Random(8530)
    log_facts()
    prop2()
    lemma4(rng)
    section3()
    section4_numbers(rng)
    section4_structure(rng)
    section5()
    lemma3()
    print("verify_constants: all checks passed")
