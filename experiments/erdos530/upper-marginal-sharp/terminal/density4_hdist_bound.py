#!/usr/bin/env python3
"""DENSITY4_HDIST_BOUND (Erdős #530, BOUND part P6π): the Σ1/σ bound on the h6 >= 1 fraction under the
uniform-positions model, and a tail / max-h6 bound, evaluated on the 16 rows of DENSITY4_HDIST_SEEDS
and the 5 rows (L=6, k=8, seeds 1-5) of DENSITY4_HDIST_K8 (layouts from density4_hdist_k8.chosen_k8).

Model (DENSITY4_HDIST_BOUND.md §1): for each pool j the position set pos_j is a uniform w-subset of
{0..P-1}, independent of the ruler D_j and of the other pools' slots sigma_j'.  By Lemma 1 of
DENSITY4_HDIST_SEEDS, h6 of a wheel pair of pool j depends only on pos_j, D_j and the slots.

For each row (layout rebuilt exactly as density4_hdist_seeds does, from density4_seeds.log) this prints
  * measured: the h6 histogram over every wheel pair (density4_hdist_seeds.div_hist, imported unchanged);
  * exact:    E[#pairs with h6 >= t] under the model, computed exactly (Fraction) from the gap law
              E#{p<q in pos: q-p=g} = (P-g) w(w-1)/(P(P-1));
  * U_t:      the paper bound of Theorem 1 (t = 1) and Theorem 3 (t >= 2);
  * t*:       the deterministic bound of Theorem 2 on max h6 (largest |J| with lcm(slots in J) <= delta_max);
  * the [heuristic] mean_j sum_{j' != j} 1/slot_j' of DENSITY4_HDIST_SEEDS for comparison.
Assertions: exact <= U_t for every t (checks the proofs numerically); measured max h6 <= t* (Theorem 2 is
deterministic, so it must hold for the seeded run); measured #(h6 >= 1) <= U_1 + 4 sd, with sd the exact model
standard deviation (U_1 bounds an expectation, so this is a check on the seeded sample, not a theorem).
stdlib only; run with python3 -IB and assertions on.
"""
import math
import sys
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
_argv, sys.argv = sys.argv, sys.argv[:1]   # density4_hdist reads sys.argv at import time
import density4_hdist as hd  # noqa: E402
import density4_hdist_seeds as hs  # noqa: E402
import density4_hdist_k8 as hk8  # noqa: E402
import density4_random as d4r  # noqa: E402
sys.argv = _argv


def lcm(xs):
    out = 1
    for x in xs:
        out = out * x // math.gcd(out, x)
    return out


def ap(sig, M, c, P):
    """All g in [1, P-1] with M | sig*g + c (one residue class mod M/gcd(sig, M), or none)."""
    gam = math.gcd(sig, M)
    if c % gam:
        return []
    m = M // gam
    if m == 1:
        return list(range(1, P))
    g0 = (-(c // gam) * pow(sig // gam, -1, m)) % m
    if g0 == 0:
        g0 = m
    return list(range(g0, P, m))


def variance(f, P, w):
    """Exact Var of N = sum over position pairs {p < q} of the uniform w-subset X of {0..P-1} of f(q - p)
    (the same-position part of the count is deterministic).  With pi_r = (w)_r / (P)_r:
    E N^2 = F2 pi_2 + T1 pi_3 + T0 pi_4, F2 = sum_e f(e)^2, T1 = sum_v s_v^2 - 2 F2 (ordered pairs of distinct
    edges sharing one vertex), T0 = F^2 - F2 - T1, s_v = sum_{e containing v} f(e)."""
    cum = [0] * P
    acc = 0
    for g in range(P):
        acc += f.get(g, 0)
        cum[g] = acc
    F = sum((P - g) * v for g, v in f.items())
    F2 = sum((P - g) * v * v for g, v in f.items())
    sv2 = sum((cum[P - 1 - v] + cum[v]) ** 2 for v in range(P))
    T1 = sv2 - 2 * F2
    T0 = F * F - F2 - T1

    def pi(r):
        return Fraction(math.perm(w, r), math.perm(P, r))
    mean = F * pi(2)
    return F2 * pi(2) + T1 * pi(3) + T0 * pi(4) - mean * mean


def pool_terms(pools, j, P, w, kmax):
    """For pool j: exact model expectations E[#pairs with h6 >= t] (t = 1..kmax), the paper bounds U_t,
    the deterministic t*_j, and the per-(j') quantities of Theorem 1."""
    p = pools[j]
    sig, S, D = p["slot"], p["S"], p["D"]
    others = [q["slot"] for i, q in enumerate(pools) if i != j]
    cs = [d2 - d1 for d1 in D for d2 in D]                          # 36 ordered mark pairs (two-position)
    same = [d2 - d1 for d1, d2 in combinations(D, 2)]               # 15 same-position mark pairs
    dmax = sig * (P - 1) + S
    pw = Fraction(w * (w - 1), P * (P - 1))                         # gap law weight per unit (P - g)
    cw2 = Fraction(w * (w - 1), 2)
    # exact: h(g, c) = #{j' : slot_j' | sig*g + c}
    exact = [Fraction(0)] * (kmax + 1)
    ft = [Counter() for _ in range(kmax + 1)]                       # ft[t][g] = #{c in cs : h(g, c) >= t}
    for c in cs:
        h = Counter()
        for M in others:
            for g in ap(sig, M, c, P):
                h[g] += 1
        for g, v in h.items():
            for t in range(1, v + 1):
                ft[t][g] += 1
                exact[t] += (P - g) * pw
    for c in same:
        v = sum(1 for M in others if c % M == 0)
        for t in range(1, v + 1):
            exact[t] += w
    # paper bounds U_t: sum over t-subsets J of other pools with lcm_J <= delta_max
    U = [Fraction(0)] * (kmax + 1)
    tstar = 0
    for t in range(1, len(others) + 1):
        for J in combinations(others, t):
            L = lcm(J)
            if L > dmax:
                continue
            tstar = max(tstar, t)
            gam = math.gcd(sig, L)
            A = sum(1 for c in cs if c % gam == 0)
            per = Fraction(2, P) if L // gam >= P - 1 else Fraction(gam, L) + Fraction(2, P)
            U[t] += A * cw2 * per + w * sum(1 for c in same if c % L == 0)
    # Theorem 1's per-j' data (t = 1)
    t1 = []
    for M in others:
        gam = math.gcd(sig, M)
        t1.append((M, gam, sum(1 for c in cs if c % gam == 0)))
    return exact, U, tstar, dmax, t1, [None] + [variance(ft[t], P, w) for t in range(1, kmax + 1)]


def main():
    t0 = time.time()
    ch = hs.chosen_rows()
    rows = [(L, k, seed, ch[(L, k, seed)]) for L, k in hs.ROWS for seed in hs.SEEDS]
    ch8 = hk8.chosen_k8()                                   # P6κ's accepted L=6, k=8 layouts (seeds 1-5)
    rows += [(L, k, seed, ch8[(L, k, seed)]) for (L, k, seed) in sorted(ch8) if (L, k) == (hk8.L, hk8.K)]
    assert len(rows) == 21
    print("== DENSITY4_HDIST_BOUND: model expectation, paper bounds and measured h6 on the 16 HDIST_SEEDS rows "
          "+ the 5 HDIST_K8 rows (L=6, k=8, seeds 1-5) ==")
    print("model: pos_j uniform w-subset of {0..P-1}, independent of D_j and all slots (DENSITY4_PROOF Lemma 5's model,")
    print("applied to the pool that owns the pair; the seeded script draws D_j, pos_j and later rulers from one stream)")
    summary = []
    for L, k, seed, chosen in rows:
        hh, P, S_log, R_log = chosen
        assert hh == hs.HH
        H = d4r.make_host(L, "ordinary", k, hh, P, seed)
        assert H["S"] == S_log and H["R"] == R_log
        pools = hd.pools_of(H)
        w = H["w"]
        npairs = k * math.comb(6 * w, 2)
        meas = hs.div_hist(pools)                       # = h6 histogram (Lemma 1; asserted in hs)
        assert sum(meas.values()) == npairs
        slots = [q["slot"] for q in pools]
        print()
        print(f"-- L={L} k={k} seed={seed} P={P} w={w} slots={slots} pairs={npairs}")
        Ex = [Fraction(0)] * k
        Ut = [Fraction(0)] * k
        tst = []
        vart = [Fraction(0)] * k                          # pools are independent in the model
        for j in range(k):
            exact, U, tstar, dmax, t1, vj = pool_terms(pools, j, P, w, k - 1)
            for t in range(1, k):
                assert vj[t] >= 0
                vart[t] += vj[t]
            for t in range(1, k):
                Ex[t] += exact[t]
                Ut[t] += U[t]
            tst.append(tstar)
            print(f"   pool {j}: slot {slots[j]} delta_max {dmax} t* {tstar}; (slot_j', gcd, A_jj') "
                  + " ".join(f"({M},{g},{A})" for M, g, A in t1))
        mx = max(meas)
        print(f"   t   measured#(h6>=t)   exact E#(h6>=t)   bound U_t       [fractions: measured / exact / U_t]")
        for t in range(1, k):
            mt = sum(c for x, c in meas.items() if x >= t)
            assert Ex[t] <= Ut[t], (L, k, seed, t)           # Theorems 1 and 3 hold for the exact model value
            print(f"   {t}   {mt:>10}   {float(Ex[t]):>16.3f}   {float(Ut[t]):>12.3f}     "
                  f"{mt / npairs:.6f} / {float(Ex[t]) / npairs:.6f} / {float(Ut[t]) / npairs:.6f}")
        # Theorem 2 (deterministic): per pool, h6 <= t*_j
        per_pool_max = hs_pool_max(pools)
        for j in range(k):
            assert per_pool_max[j] <= tst[j], (L, k, seed, j)
        m1 = sum(c for x, c in meas.items() if x >= 1)
        f_meas, f_ex, f_U = m1 / npairs, float(Ex[1]) / npairs, float(Ut[1]) / npairs
        var = vart[1]
        sd = math.sqrt(var)
        z = (m1 - float(Ex[1])) / sd
        # sample check (not a theorem): Cantelli gives Pr[N >= E + 4 sd] <= 1/17 under the model
        assert m1 <= float(Ut[1]) + 4 * sd, (L, k, seed, m1, float(Ut[1]), sd)
        heur = sum(sum(1 / q["slot"] for i, q in enumerate(pools) if i != j) for j in range(k)) / k
        pmax = [min(1.0, float(Ut[t])) for t in range(1, k)]
        print(f"   max h6 measured {mx} (per pool {per_pool_max}) <= t* {max(tst)} (per pool {tst})")
        print(f"   Markov: Pr[max h6 >= t] <= min(1, U_t): " + " ".join(f"t={t}:{pmax[t - 1]:.4g}" for t in range(1, k)))
        print(f"   frac h6>=1: measured {f_meas:.6f} exact-model {f_ex:.6f} U_1 {f_U:.6f} "
              f"[heuristic] sum1/slot {heur:.6f}; measured/U_1 {f_meas / f_U:.3f}")
        print(f"   model sd of #(h6>=1) {sd:.3f}; z = (measured - exact E)/sd = {z:+.2f}; "
              f"(measured - U_1)/sd = {(m1 - float(Ut[1])) / sd:+.2f}")
        # Pr[N_t > 0] for N_t = #(h6 >= t): second moment (Paley-Zygmund) below, Markov above
        pz = [Ex[t] ** 2 / (vart[t] + Ex[t] ** 2) if Ex[t] > 0 else Fraction(0) for t in range(1, k)]
        for t in range(1, k):
            assert pz[t - 1] <= min(1, Ex[t])
        print(f"   model Pr[#(h6>=t) > 0] (event: at least one pair) in [E^2/E[N^2], min(1,E)], rounded outwards: "
              + " ".join(f"t={t}:[{down5(pz[t - 1])},{up5(min(Fraction(1), Ex[t]))}] (Var {float(vart[t]):.6f})"
                         for t in range(1, k)))
        summary.append((L, k, seed, P, f_meas, f_ex, f_U, heur, mx, max(tst), z))
        print(f"row L={L} k={k} seed={seed} done {time.time() - t0:.0f} s", file=sys.stderr, flush=True)
    print()
    print("== summary ==")
    print(f"{'L':>3} {'k':>3} {'seed':>4} {'P':>6} {'measured':>9} {'exact E':>9} {'U_1':>9} {'sum1/sl':>9} {'meas/U1':>8} {'maxh6':>5} {'t*':>3} {'z':>6}")
    for L, k, seed, P, fm, fe, fu, he, mx, ts, z in summary:
        print(f"{L:>3} {k:>3} {seed:>4} {P:>6} {fm:>9.6f} {fe:>9.6f} {fu:>9.6f} {he:>9.6f} {fm / fu:>8.3f} {mx:>5} {ts:>3} {z:>+6.2f}")
    print(f"all {len(summary)} rows: exact <= U_t for every t; max h6 <= t*; measured #(h6>=1) <= U_1 + 4 sd. "
          f"measured/U_1 range {min(s[4] / s[6] for s in summary):.3f}-{max(s[4] / s[6] for s in summary):.3f}")
    gcd_example()
    print(f"done {time.time() - t0:.0f} s", file=sys.stderr)


def gcd_example(q=1001, P=2000, w=20):
    """Slots q and 3q (north-wren, review of 8d569983): every equal-mark pair of pool 1 at distinct positions has
    delta = 3q*g, divisible by q, in EVERY layout; so the h6 >= 1 fraction is >= 6 C(w,2) / (2 C(6w,2)) -> 1/12,
    while the mean reciprocal sum is 2/(3q)."""
    A = [0, 1, 3, 7, 15]
    pools = [dict(slot=q, S=(q - 1) // 2, D=sorted(A + [(q - 1) // 2])),
             dict(slot=3 * q, S=(3 * q - 1) // 2, D=sorted([16 * a for a in A] + [(3 * q - 1) // 2]))]
    diffs = []
    for p in pools:
        assert p["slot"] == 2 * p["S"] + 1 and p["D"][-1] == p["S"]
        dd = [b - a for a, b in combinations(p["D"], 2)]
        assert len(set(dd)) == 15                                   # each ruler is Sidon (Golomb)
        diffs += dd
    assert len(set(diffs)) == 30                                    # positive differences disjoint across pools
    npairs = 2 * math.comb(6 * w, 2)
    ex = sum(pool_terms(pools, j, P, w, 1)[0][1] for j in range(2))
    floor_det = 6 * math.comb(w, 2)                                 # equal-mark two-position pairs of pool 1
    assert ex >= floor_det
    print()
    print(f"== gcd example: slots {q}, {3 * q}; rulers {pools[0]['D']}, {pools[1]['D']}; P={P} w={w} ==")
    print(f"   exact model frac h6>=1 {float(ex) / npairs:.6f} >= deterministic floor 6C(w,2)/(2C(6w,2)) "
          f"{floor_det / npairs:.6f} (-> 1/12 = {1 / 12:.6f} as w grows); mean sum 1/slot {2 / (3 * q):.6f}")


def down5(x):
    """x rounded down to 5 decimals (exact, from a Fraction)."""
    return f"{math.floor(x * 10 ** 5) / 10 ** 5:.5f}"


def up5(x):
    """x rounded up to 5 decimals (exact, from a Fraction)."""
    return f"{math.ceil(x * 10 ** 5) / 10 ** 5:.5f}"


def hs_pool_max(pools):
    """max over pool j's wheel pairs of #{j' != j : slot_j' | v - u}, per pool (direct scan, as hs.div_hist)."""
    out = []
    for j, p in enumerate(pools):
        sl = [q["slot"] for i, q in enumerate(pools) if i != j]
        st = p["sites"]
        best = 0
        for a in range(len(st)):
            u = st[a]
            for v in st[a + 1:]:
                d = v - u
                best = max(best, sum(1 for x in sl if d % x == 0))
        out.append(best)
    return out


if __name__ == "__main__":
    main()
