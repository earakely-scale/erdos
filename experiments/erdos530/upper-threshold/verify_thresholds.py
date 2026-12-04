"""Independent recomputation for upper-threshold/NOTES.md (Theorem 1).

Does not import or copy upper-threshold/check.py.  The formulas are typed from
NOTES.md (sections 1-7); real numbers are enclosed with mpmath's interval
arithmetic (mpmath.iv, 600 bits, outward rounding), rationals are exact
Fractions.  Parts:

  1. the four margins (6), (7), (8), (11) and every side condition, at the three
     powers of two and at the three integers N0 of Theorem 1; a strictly negative
     margin at N0 - 1; an own bisection that must land on the same N0;
  2. Lemma 2 (graph exponential moment) on all labelled graphs with at most five
     vertices at two parameter pairs, and on random graphs with 6-8 vertices;
  3. the middle-pass grid inequality, with charges from an own KKT solve and an
     exact rational evaluation of 2*A*l - a^T G a at the 17 centres;
  4. the R = 32 window certificate at cutoff 7/25, by running the independent
     verifier upper-large-deficit/verify_independent.py with its constant R_CUT
     replaced (that file does not use check.py's method; see its docstring);
  5. the accounting behind (1) on simulated runs of the five rules;
  6. the incidence count and partner structure of section 3 on random instances
     (thresholds H = 2, 3, 4; "listed" maps, set-aside points and bad comparisons
     formed exactly as in the note), and the difference-count identity of section 5.

Run from the repository root:
    OPENBLAS_NUM_THREADS=1 python3 -B experiments/erdos530/upper-threshold/verify_thresholds.py
"""

import itertools
import os
import random
import sys
from fractions import Fraction as F

from mpmath import iv

iv.prec = 600
HERE = os.path.dirname(os.path.abspath(__file__))


def I(x):
    """Exact rational -> enclosing interval."""
    x = F(x)
    return iv.mpf(x.numerator) / iv.mpf(x.denominator)


R = 32
KAPPA = F(31, 32)
S_COEF = F(9749, 1000)
C_CHARGE = F(13, 1000)
V_MISS = F(1, 1000)
R_CUT = F(7, 25)
XI = F(1, 2**74)
W0 = F(17, 25) / 7 + F(8, 25) * 24          # peak of the final kernel
Z0 = W0 / 2 + C_CHARGE                      # z(0) = W(0)/2 + min(W(0)/2, c)
assert W0 / 2 > C_CHARGE
W0_MID = F(3, 32) + F(1, 4)                 # peak of the middle kernel
O_INIT = F(124, R) + V_MISS

# (t_i, beta_i, C_*) of section 4 and the table of section 7: (D, T, V, h) per pass.
PASS_INPUT = ((F(9, 8), F(114, 100), 6), (F(1, 2), F(51, 100), 6), (S_COEF / R, F(305, 1000), 2))
ROWS = {
    "117/118": (118, F(1067, 1000), None, (
        (11_217_000, 7355 * 10**11, 4823 * 10**19, F(2365, 100)),
        (3_272_000, 7310 * 10**10, 1633 * 10**18, F(2056, 100)),
        (147_900, 2306 * 10**8, 3594 * 10**14, F(24)))),
    "117/118, K=35/4": (118, F(107126, 100000), 1 + F(35, 128), (
        (14_852_000, 1288 * 10**12, 1117 * 10**20, F(2487, 100)),
        (4_254_000, 1253 * 10**11, 3691 * 10**18, F(2733, 100)),
        (69_940, 1456 * 10**8, 3030 * 10**14, F(78)))),
    "102/103": (103, F(101421, 100000), 1 + F(35, 128), (
        (460_200_000, 1227 * 10**15, 3271 * 10**24, F(4310, 100)),
        (142_400_000, 1307 * 10**14, 1200 * 10**23, F(4747, 100)),
        (3_847_000, 1057 * 10**11, 2902 * 10**18, F(24636, 100)))),
}
CLAIMED = {
    "117/118": (15036406656661827226044581419566551671930805047612, 164, 2),
    "117/118, K=35/4": (80359010724890192733250116009184246669981727563651, 166, 1),
    "102/103": (67213899166173285376119139326144467207475176360602453760860, 196, 1),
}
NAMES = ("(6)", "(7)", "(8)", "(11)")


def rational_part(name):
    """Everything in sections 2-4 and 6 that does not depend on m, exactly."""
    den, y, width, passes = ROWS[name]
    q = (KAPPA * den / (den - 1)) ** 2
    assert F(1, 2) < q < 1 and y > 1
    o = O_INIT
    out = []
    for (D, T, V, h), (t, beta, cstar) in zip(passes, PASS_INPUT):
        P = 2 * D
        assert D >= 3 and T > P and V > 2 * T
        d = F(D + P, T) + F(3 * T + (P + 3) * (D + P), V)
        assert d < 1
        cp = (F(1, D) + d) / (1 - d)
        cm = (F(1, D) + F(P, T) + F(2 * T + (P + 3) * P, V)) / (1 - d)
        assert h * h > 2 * beta
        theta = 2 * (beta * h / (h * h - 2 * beta)) ** 2
        o_next = t + theta + XI
        f = cp * o - cm * o_next
        n = KAPPA + o + XI
        assert 0 < f < KAPPA and cp * o < KAPPA and o_next < beta and o_next < o
        rho = f / n
        assert 0 < rho < 1
        # C_* >= sqrt(2 beta) + beta sqrt(1 + beta)
        assert (iv.sqrt(I(2 * beta)) + I(beta) * iv.sqrt(I(1 + beta))).b < cstar
        out.append(dict(D=D, P=P, T=T, V=V, h=h, t=t, beta=beta, cstar=cstar,
                        cp=cp, cm=cm, f=f, n=n, rho=rho, o_in=o, o_out=o_next))
        o = o_next
    a = KAPPA + o + XI
    assert 1 < a < F(1273730, 10**6)
    if width is not None:
        assert a < width
    delta = 1 - q
    A = delta + q * y
    B = delta**2 + (1 - delta**2) * y
    assert A * A - B == q * q * y * (y - 1) and B - A == q * delta * (y - 1)
    L_alpha, L_n = iv.log(I(A * A / B)), iv.log(I(B / A))
    logs = [iv.log(1 / I(p["rho"])) for p in out]
    # positivity of the coefficients of (10) at x_0, x_1, x_2, x_3
    assert (I(out[0]["cp"]) * logs[0] + I(out[0]["rho"])).a > 0
    for i in (0, 1):
        assert (I(out[i + 1]["rho"]) + I(out[i + 1]["cp"]) * logs[i + 1]
                - I(out[i]["cm"]) * logs[i]).a > 0
    assert (L_n - I(out[2]["cm"]) * (logs[2] + L_alpha)).a > 0
    return q, y, out, a, L_alpha, L_n, logs


def margins(name, N):
    """Intervals for right minus left of (6), (7), (8), (11) at the integer N."""
    q, y, passes, a, L_alpha, L_n, logs = rational_part(name)
    M = N * q.denominator // q.numerator          # floor(N / q)
    assert q * M <= N < q * (M + 1) and N <= M <= 2 * N
    m = iv.sqrt(iv.mpf(M))
    assert m.a > 2**74 and 2**74 > 10**14 * R**2 and (1 / m).b < I(F(1, 4000))
    root_m = iv.sqrt(m)
    out = []
    for i, p in enumerate(passes):
        b_m = ((4 * I(p["h"] * p["beta"] * p["D"]) + p["cstar"]) / root_m
               + I(p["beta"] * (17 * p["D"] + 2 * p["V"] + 12 * p["T"] + 2)) / m)
        f = p["f"]
        pad = max(F(0), R * f - F(1, 10**5))
        if i == 0:
            out.append(I((KAPPA - f) * (p["t"] + KAPPA - f)) - (2 + 1 / m + b_m))
        elif i == 1:
            out.append(I(F(172, 1000)) - (I(F(5, 2) * pad) + R * R * I(W0_MID) * (1 / m + b_m)))
        else:
            out.append(I(F(18, 1000)) - (I((2 + 2 * S_COEF / R) * pad)
                                         + R * R * (I(W0) / m + 2 * I(Z0) * b_m)
                                         + 2 * I(C_CHARGE) * (R / m) * (2 * I(S_COEF) + R / m)))
    # section 1: fingerprint
    p3 = I(F(201, 100) * R / R_CUT) * iv.log(4 * m / I(V_MISS)) / m
    pp = iv.exp(iv.log(p3) / 3)
    assert pp.b < I(F(1, 1000)).a and F(201, 100) * (1 - F(3, 1000)) >= 2
    assert (pp * m).a > 4 * 10**6                 # Chebyshev step: 10^6/(pm) < 1/4
    pi = I(F(97, 100)) * pp
    H0 = pi * (1 + iv.log(m / pi))
    # section 5: independent sets of the last graph
    last = passes[2]
    L = F(last["V"], 4) + last["T"]
    C_L = 2 + iv.sqrt(I(1 + 8 * L)) + I(4 * L)
    u = C_L / (2 * m) + iv.sqrt(C_L / m + C_L * C_L / (4 * m * m))
    records = sum((I(p["f"]) * (1 + lg) for p, lg in zip(passes, logs)), iv.mpf(0))
    left = H0 + records + 4 * iv.log(2 * m * m) / m
    right = I(KAPPA) * iv.log(I(y)) - (1 + u + I(last["f"])) * L_alpha - I(a) * L_n
    out.append(right - left)
    return out


def certified(name, N):
    return all(x.a > 0 for x in margins(name, N))


def part_thresholds():
    for name, (n0, power, binding) in CLAIMED.items():
        dy = margins(name, 2**power)
        assert all(x.a > 0 for x in dy)
        at = margins(name, n0)
        assert all(x.a > 0 for x in at), name
        before = margins(name, n0 - 1)
        failing = [NAMES[i] for i, x in enumerate(before) if x.b < 0]
        assert failing == [NAMES[binding]], (name, failing)
        assert 2**(power - 1) < n0 <= 2**power
        lo, hi = 2**150, 2**230
        assert not certified(name, lo) and certified(name, hi)
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if certified(name, mid):
                hi = mid
            else:
                lo = mid
        assert hi == n0, (name, hi)
        for far in (2**300, 2**720, 2**3000):
            assert certified(name, far)
        a = rational_part(name)[3]
        print(f"{name}: own bisection gives N0 = {hi} (equal to the note's), "
              f"2^{power - 1} < N0 <= 2^{power}; a < {float(a):.8f}")
        print("   margins at 2^%d:" % power,
              ", ".join(f"{NAMES[i]} >= {float(x.a):.6g}" for i, x in enumerate(dy)))
        print("   margins at N0:  ",
              ", ".join(f"{NAMES[i]} >= {float(x.a):.3g}" for i, x in enumerate(at)))
        print(f"   at N0 - 1 only {failing[0]} fails: upper bound "
              f"{float(before[binding].b):.3g} < 0")


def alpha_table(n, edges):
    alpha = [0] * (1 << n)
    for s in range(1, 1 << n):
        e = next((e for e in edges if e & s == e), None)
        if e is None:
            alpha[s] = bin(s).count("1")
        else:
            bit = e & -e
            alpha[s] = max(alpha[s ^ bit], alpha[s ^ (e ^ bit)])
    return alpha


def moment_ok(n, edges, q, y):
    d = 1 - q
    A, B = d + q * y, d * d + (1 - d * d) * y
    alpha = alpha_table(n, edges)
    lhs = sum(q ** bin(s).count("1") * d ** (n - bin(s).count("1")) * y ** alpha[s]
              for s in range(1 << n))
    rhs = A ** (2 * alpha[-1] - n) * B ** (n - alpha[-1])
    matching = all(e & g == 0 for e, g in itertools.combinations(edges, 2))
    return lhs <= rhs and (not matching or lhs == rhs)


def part_lemma2():
    count = 0
    for q, y in ((F(19, 20), F(107, 100)), (F(2, 5), F(3))):
        for n in range(6):
            pairs = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(n), 2)]
            for g in range(1 << len(pairs)):
                assert moment_ok(n, [e for k, e in enumerate(pairs) if g >> k & 1], q, y)
                count += 1
    rng = random.Random(530)
    for _ in range(200):
        n = rng.randint(6, 8)
        dens = rng.choice((0.1, 0.3, 0.6))
        edges = [(1 << i) | (1 << j) for i, j in itertools.combinations(range(n), 2)
                 if rng.random() < dens]
        assert moment_ok(n, edges, F(rng.randint(1, 19), 20), 1 + F(rng.randint(1, 40), 10))
        count += 1
    print(f"Lemma 2: inequality (and equality on matchings with isolates) on {count} graphs, exact rationals")


def part_middle_grid():
    import numpy as np

    n = R + 1
    G = [[F(3, 32) * max(F(0), 1 - F(abs(j - k), 8)) + (F(1, 4) if j == k else 0)
          for k in range(n)] for j in range(n)]
    Gf = np.array([[float(x) for x in row] for row in G])
    A = F(31) - F(1, 10**5)
    least = None
    for i in range(R // 2 + 1):
        lin = 16 * Gf[i]
        # active-set solve of min u^T G u + lin.u, u >= 0, sum u = A (floating point proposal)
        support = list(range(n))
        for _ in range(200):
            k = len(support)
            K = np.zeros((k + 1, k + 1))
            K[:k, :k] = 2 * Gf[np.ix_(support, support)]
            K[:k, k] = -1
            K[k, :k] = 1
            rhs = np.concatenate([-lin[support], [float(A)]])
            sol = np.linalg.solve(K, rhs)
            u, lam = sol[:k], sol[k]
            if u.min() < -1e-12:
                support.pop(int(u.argmin()))
                continue
            full = np.zeros(n)
            full[support] = u
            grad = 2 * Gf @ full + lin
            enter = [j for j in range(n) if j not in support and grad[j] < lam - 1e-10]
            if not enter:
                break
            support = sorted(support + [min(enter, key=lambda j: grad[j])])
        a = [F(round(x * 2**40), 2**40) for x in full]
        Ga = [sum(G[j][k] * a[k] for k in range(n)) for j in range(n)]
        level = min(Ga[j] + 8 * G[i][j] for j in range(n))
        bound = 2 * A * level - sum(a[j] * Ga[j] for j in range(n))
        assert level > 0 and bound > 32 + F(172, 1000), (i, float(bound))
        least = (bound, i) if least is None else min(least, (bound, i))
    print(f"Middle pass: exact lower bound > 32.172 at centres 0..16; least {float(least[0]):.6f} at centre {least[1]}")


def part_window():
    path = os.path.join(HERE, "..", "upper-large-deficit", "verify_independent.py")
    with open(path) as fh:
        source = fh.read()
    old = "R_CUT = F(1, 10**4)"
    assert source.count(old) == 1
    scope = {"__name__": "verify_independent_cutoff", "__file__": os.path.abspath(path)}
    exec(compile(source.replace(old, "R_CUT = F(7, 25)"), path, "exec"), scope)
    assert scope["R_CUT"] == R_CUT
    rows = [t for t in scope["TESTS"] if t.inverse_deficit == R]
    assert len(rows) == 1 and rows[0].half_size == 62 and not rows[0].uniform
    out = scope["check_row"](scope["Row"](rows[0]))
    assert not out.startswith("FAIL"), out
    print("Window certificate, R = 32, s = 62, cutoff 7/25 (independent verifier):", out)


def part_refinement(runs=150):
    """Five rules with thresholds D, P = 2D, T, 2T, V; check the counts behind (1)."""
    rng = random.Random(1)
    totals = [0, 0, 0]
    for _ in range(runs):
        top = rng.randint(30, 60)
        dens = rng.choice((0.5, 0.7, 0.9))
        C = {x for x in range(1, top + 1) if rng.random() < dens}
        target, sums = set(), set()
        for x in rng.sample(sorted(C), len(C)):
            new = {x + z for z in target} | {2 * x}
            if not new & sums:
                target.add(x)
                sums |= new
        D = rng.choice((3, 4))
        P = 2 * D
        T = rng.choice((P + 1, P + 3, 15))
        V = rng.choice((2 * T + 1, 2 * T + 5, 3 * T))
        quads = set()
        for x, z, w in itertools.combinations(sorted(C), 3):
            for v in (x + z - w, x + w - z, z + w - x):
                if v in C and v not in (x, z, w):
                    quads.add(frozenset((x, z, w, v)))
        U, rec, G, L = set(C), set(), set(), set()
        e_ins = t_ins = 0

        def remove(v):
            nonlocal G, L
            U.discard(v)
            G = {e for e in G if v not in e}
            L = {t for t in L if v not in t}

        def add_edge(e):
            nonlocal e_ins, L
            assert e not in G and e <= U
            G.add(e)
            e_ins += 1
            L = {t for t in L if not e <= t}

        while True:
            order = sorted(U)
            deg = {v: 0 for v in order}
            for e in G:
                for v in e:
                    deg[v] += 1
            tdeg = {v: 0 for v in order}
            tpair = {}
            for t in L:
                for v in t:
                    tdeg[v] += 1
                for pr in itertools.combinations(sorted(t), 2):
                    tpair.setdefault(pr, []).append(t)
            assert all(x < D + P for x in deg.values())
            assert all(x < 3 * T for x in tdeg.values())
            assert all(len(x) < P + 3 for x in tpair.values())
            v = next((v for v in order if deg[v] >= D), None)
            if v is not None:
                if v in target:
                    nb = [w for e in G if v in e for w in e if w != v]
                    assert len(nb) >= D and not any(w in target for w in nb)
                    rec.add(v)
                    remove(v)
                    for w in nb:
                        remove(w)
                else:
                    remove(v)
                continue
            pairs = list(itertools.combinations(order, 2))
            pr = next((pr for pr in pairs if len(tpair.get(pr, ())) >= P), None)
            if pr is not None:
                ps = frozenset(pr)
                if ps <= target:
                    third = {next(iter(t - ps)) for t in tpair[pr]}
                    assert len(third) >= P and not third & target
                    rec |= ps
                    for w in list(ps) + sorted(third):
                        remove(w)
                else:
                    add_edge(ps)
                continue
            v = next((v for v in order if tdeg[v] >= T), None)
            if v is not None:
                if v in target:
                    comp = [t - {v} for t in L if v in t]
                    assert len(set(comp)) >= T
                    rec.add(v)
                    remove(v)
                    for e in comp:
                        add_edge(frozenset(e))
                else:
                    remove(v)
                continue
            active = [qd for qd in quads if qd <= U
                      and not any(frozenset(e) in G for e in itertools.combinations(qd, 2))
                      and not any(frozenset(t) in L for t in itertools.combinations(qd, 3))]
            qpair = {}
            for qd in active:
                for pr in itertools.combinations(sorted(qd), 2):
                    qpair.setdefault(pr, []).append(qd)
            pr = next((pr for pr in pairs if len(qpair.get(pr, ())) >= 2 * T), None)
            if pr is not None:
                ps = frozenset(pr)
                if ps <= target:
                    comp = [qd - ps for qd in qpair[pr]]
                    rec |= ps
                    remove(pr[0])
                    remove(pr[1])
                    for e in comp:
                        add_edge(frozenset(e))
                else:
                    add_edge(ps)
                continue
            v = next((v for v in order if sum(1 for qd in active if v in qd) >= V), None)
            if v is not None:
                if v in target:
                    comp = [qd - {v} for qd in active if v in qd]
                    rec.add(v)
                    remove(v)
                    for t in comp:
                        assert t not in L
                        L.add(frozenset(t))
                        t_ins += 1
                else:
                    remove(v)
                continue
            break
        seed = target - rec
        assert rec <= target <= rec | U
        assert not any(e <= seed for e in G) and not any(t <= seed for t in L)
        o, x, f = len(C) - len(target), len(U - seed), len(rec)
        assert e_ins <= (D + P) * (o + f) - P * x
        assert t_ins <= 3 * T * (o + f) - 2 * T * x + (P + 3) * e_ins
        assert F(f) <= F(o - x, D) + F(e_ins, T) + F(t_ins, V)
        totals[0] += f
        totals[1] += e_ins
        totals[2] += t_ins
    print(f"Section 2 accounting held in {runs} simulated runs "
          f"({totals[0]} recorded vertices, {totals[1]} edge and {totals[2]} triple insertions)")


def incidence_instance(rng):
    """One random instance of section 3: Sidon S, outsiders B0, a graph with S independent."""
    M=rng.randint(40,120)
    S=[];sums=set()
    for x in rng.sample(range(1,M+1),M):
        new={x+y for y in S}|{2*x}
        if not new&sums: S.append(x); sums|=new
        if len(S)>=rng.randint(5,11): break
    S=set(S)
    rest=[x for x in range(1,M+1) if x not in S]
    B0=set(rng.sample(rest,min(len(rest),rng.randint(6,30))))
    pe=rng.choice([0,.05,.2,.5])
    G=set()
    for u,v in itertools.combinations(sorted(S|B0),2):
        if u in S and v in S: continue
        if rng.random()<pe: G.add(frozenset((u,v)))
    if rng.random()<.7:
        # plant one isometry with many completions, and crossed edges x -- g(x)
        sg=rng.choice([1,-1]); off=rng.randint(-M//2,M//2) if sg==1 else rng.randint(M//2,3*M//2)
        fwd=lambda z: sg*z+off
        bwd=(lambda z: z-off) if sg==1 else fwd
        B0|={w for w in map(fwd,S) if 1<=w<=M and w not in S}
        B0|={w for w in map(bwd,S) if 1<=w<=M and w not in S}
        for x in sorted(B0):
            if fwd(x) in S and rng.random()<.8: G.add(frozenset((x,fwd(x))))
    H=rng.choice([2,3,4])
    # isometries as (sign, a): z -> sign*z + a
    def img(g,z): return g[0]*z+g[1]
    def inv(g): return (1,-g[1]) if g[0]==1 else g
    cand={(1,b-s) for b in B0 for s in S}|{(-1,b+s) for b in B0 for s in S}
    heavy={g for g in cand if sum(1 for s in S if img(g,s) in B0)>=H}
    assert (1,0) not in heavy
    listed=heavy|{inv(g) for g in heavy}
    L=len(heavy)
    cnt={x:sum(1 for g in listed if any(img(g,s)==x for s in S)) for x in B0}
    Z={x for x in B0 if cnt[x]>=2}
    assert len(Z)<=2*L*L
    if H*H>2*len(B0): assert L*(H*H-2*len(B0))<=len(B0)*H
    B=B0-Z
    if rng.random()<.5 and B: B=set(rng.sample(sorted(B),rng.randint(1,len(B))))
    for x in B: assert sum(1 for g in listed if img(g,x) in S)<=1
    Dset={abs(a-b) for a in S for b in S if a!=b}
    e=sum(1 for ed in G if ed<=S|B)
    inc=[(x,a) for x in B for a in S]
    disc=set()
    for (x,a) in inc:
        if frozenset((x,a)) in G or abs(x-a) in Dset: disc.add((x,a))
    rem=[i for i in inc if i not in disc]
    bydist={}
    for (x,a) in rem: bydist.setdefault(abs(x-a),[]).append((x,a))
    def edge(u,v): return frozenset((u,v)) in G
    surviving_pairs=[]
    bad=set()
    for d,lst in bydist.items():
        for (x,a),(y,b) in itertools.permutations(lst,2):
            if x==y or a==b: bad.add(((x,a),(y,b))); continue
            if edge(x,y): bad.add(((x,a),(y,b))); continue
            if not (edge(x,b) or edge(y,a)): bad.add(((x,a),(y,b))); continue  # edge-free quadruple
            g=(1,b-x) if b-x==y-a else (-1,x+b)
            assert img(g,x)==b and img(g,a)==y
            if g not in listed: bad.add(((x,a),(y,b)))
            else: surviving_pairs.append(((x,a),(y,b),g))
    # symmetry of badness
    for p,q in bad: assert (q,p) in bad
    disc2={p for p,q in bad}
    final=[i for i in rem if i not in disc2]
    # conclusions
    fd={}
    for (x,a) in final:
        assert abs(x-a) not in Dset
        fd.setdefault(abs(x-a),[]).append((x,a))
    for d,lst in fd.items():
        assert len(lst)<=2,(d,lst)
    partners={}
    for d,lst in fd.items():
        if len(lst)==2:
            for (x,a),(y,b) in itertools.permutations(lst,2):
                gs=[g for g in listed if img(g,x) in S]
                assert len(gs)==1 and img(gs[0],x)==b and img(gs[0],a)==y
                partners.setdefault(x,[]).append(y)
    for x,ys in partners.items(): assert len(ys)==len(set(ys))
    # count
    N1=sum(1 for (x,a) in inc if any(u!=a and x==2*a-u for u in S))
    N2=sum(1 for x in B for y in B if x!=y and (x+y)%2==0 and (x+y)//2 in S)
    V=sorted(S|B); Q1=Q2=0
    for q in itertools.combinations(V,4):
        p,qq,r,t=q
        if p+t!=qq+r: continue
        if any(edge(u,v) for u,v in itertools.combinations(q,2)): continue
        nb=sum(1 for z in q if z in B)
        if nb==1: Q1+=1
        elif nb==2: Q2+=1
    total=len(disc|disc2)
    bound=e+N1+6*e+2*Q1+2*len(B)+N2+6*e+4*(H-1)*e+4*Q2
    assert total<=bound,(total,bound)
    return total,bound,len(final),sum(1 for l in fd.values() if len(l)==2),L


def part_incidence(instances=1500):
    rng = random.Random(3)
    tot = [0] * 5
    for _ in range(instances):
        for k, val in enumerate(incidence_instance(rng)):
            tot[k] += val
    print(f"Section 3 on {instances} random instances: packing bound, set-aside bound, symmetry of bad "
          f"comparisons, multiplicity <= 2, unique partner map, distinct partners, and "
          f"discarded <= count bound all held ({tot[0]} discarded, {tot[2]} surviving, "
          f"{tot[3]} doubled lengths, {tot[4]} heavy maps)")


def part_differences(samples=3000):
    rng = random.Random(5)
    for _ in range(samples):
        top = rng.randint(8, 40)
        dens = rng.choice((0.2, 0.4, 0.7))
        J = [x for x in range(top) if rng.random() < dens]
        Js, j = set(J), len(J)
        r = {}
        for x, z in itertools.combinations(J, 2):
            r[z - x] = r.get(z - x, 0) + 1
        prog = sum(1 for x, z in itertools.combinations(J, 2) if 2 * z - x in Js)
        quad = sum(1 for x, z, w in itertools.combinations(J, 3) if z + w - x in Js and z + w - x > w)
        assert sum(v * (v - 1) // 2 for v in r.values()) == prog + 2 * quad
        assert prog * prog <= j * (prog + 2 * quad)
    print(f"Section 5: sum C(r_d,2) = P_J + 2 e_J and P_J^2 <= j (P_J + 2 e_J) on {samples} random sets")


if __name__ == "__main__":
    part_thresholds()
    sys.stdout.flush()
    part_lemma2()
    part_middle_grid()
    sys.stdout.flush()
    part_refinement()
    part_incidence()
    part_differences()
    sys.stdout.flush()
    part_window()
