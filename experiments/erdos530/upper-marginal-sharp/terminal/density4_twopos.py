#!/usr/bin/env python3
"""DENSITY4_TWOPOS (Erdős #530, BOUND part P6n): within-pool load of two-position wheel pairs.

A two-position wheel pair of pool j is alpha = (p, x), beta = (p', y) with p < p' in pos_j,
Delta = p' - p, delta = sigma*Delta + D_y - D_x. DENSITY4_TWOPOS.md, Proposition 1:

  x != y:  load_in = 1 + X(p-Delta) + X(p'+Delta) + X(mid) + N' + 2 r' + rr(delta)
  x == y:  load_in = 5 + 5 X(p-Delta) + 5 X(p'+Delta)    + 6 N' +   r' + rr(delta)

with X(q) = [q in pos], mid = (p+p')/2 when Delta is even (else X(mid) = 0),
N'  = #{q : q, q+Delta in pos, both not in {p, p'}},
r'  = #{q < c-q : q, c-q in pos, both not in {p, p'}},  c = p + p',
rr(delta) = #pairs of region sites of pool j at difference delta,
and load = load_in + cross(delta), cross = sum over other pools of their pairs at difference delta.

Part 1 checks this identity against the four-set index of density4_random (imported unchanged)
on every two-position wheel pair of several hosts.
Part 2 checks the tail bounds (Lemma 2, Theorem 3) exactly by exhaustive enumeration, small P.
Part 3 evaluates the union-bound P of Theorem 4 on DENSITY4_RANDOM's (L, k) rows, h = 3.

  python3 -IB density4_twopos.py > density4_twopos.log
stdlib only (+ the repo modules density4_random imports); run with assertions on.
"""
import functools
import math
import resource
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]

REL = 1e-12


# ---------------------------------------------------------------- the formula (Proposition 1)

def components(pos_set, p, pp):
    """(X1, X2, Xmid, N', r') for the position pair p < pp."""
    D = pp - p
    c = p + pp
    X1 = int(p - D in pos_set)
    X2 = int(pp + D in pos_set)
    Xm = int(D % 2 == 0 and (c // 2) in pos_set)
    excl = (p, pp)
    Np = sum(1 for q in pos_set if q + D in pos_set and q not in excl and q + D not in excl)
    rp = sum(1 for q in pos_set if q < c - q and (c - q) in pos_set and q not in excl and (c - q) not in excl)
    return X1, X2, Xm, Np, rp


def formula_in(same, comp):
    X1, X2, Xm, Np, rp = comp
    if same:
        return 5 + 5 * X1 + 5 * X2 + 6 * Np + rp
    return 1 + X1 + X2 + Xm + Np + 2 * rp


def part1(rows):
    import density4_random as d4
    from density4_random import make_host, BlockRefiner
    print("== Part 1: Proposition 1 against the four-set index (density4_random, unchanged)")
    total, mism = 0, 0
    for (L, k, P, seed) in rows:
        t0 = time.time()
        H = make_host(L, "ordinary", k, 3, P, seed)
        ref = BlockRefiner(H, L, "ordinary")
        # per block: Counter of pair differences, split into region pairs and all pairs
        bdiff, rdiff = [], []
        for b, blk in enumerate(H["blocks"]):
            c_all, c_reg = Counter(), Counter()
            reg = [v for v in blk if H["kind"][v][0] != "wheel"]
            for i, u in enumerate(blk):
                for v in blk[i + 1:]:
                    c_all[v - u] += 1
            for i, u in enumerate(reg):
                for v in reg[i + 1:]:
                    c_reg[v - u] += 1
            bdiff.append(c_all)
            rdiff.append(c_reg)
        # wheel sites of each block: site -> (position, label index)
        lab = {}
        pos = defaultdict(set)
        for r in H["rows"]:
            b, pp = H["kind"][r[0]][1], H["kind"][r[0]][2]
            pos[b].add(pp)
            for x, v in enumerate(r):
                lab[v] = (b, pp, x)
        n = 0
        hist = Counter()
        comp_cache = {}
        maxload = Counter()
        for b in sorted(pos):
            sites = sorted(v for v, t in lab.items() if t[0] == b)
            for i, u in enumerate(sites):
                bu, pu, xu = lab[u]
                for v in sites[i + 1:]:
                    _, pv, xv = lab[v]
                    if pu == pv:
                        continue
                    p, pp, x, y = (pu, pv, xu, xv) if pu < pv else (pv, pu, xv, xu)
                    key = (b, p, pp)
                    if key not in comp_cache:
                        comp_cache[key] = components(pos[b], p, pp)
                    comp = comp_cache[key]
                    a, z = min(u, v), max(u, v)
                    delta = z - a
                    rr = rdiff[b][delta]
                    cross = sum(c[delta] for bb, c in enumerate(bdiff) if bb != b)
                    pred = formula_in(x == y, comp) + rr + cross
                    load = len(ref.by_pair.get((a, z), ()))
                    n += 1
                    if pred != load:
                        mism += 1
                        if mism <= 5:
                            print("  MISMATCH", (L, k, P, seed), (a, z), load, pred, comp, rr, cross)
                    hist[("same" if x == y else "diff", load - rr - cross)] += 1
                    cls = "same" if x == y else "diff"
                    maxload[cls] = max(maxload[cls], load)
                    maxload["rr"] = max(maxload["rr"], rr)
                    maxload["cross"] = max(maxload["cross"], cross)
        total += n
        print(f"  L={L} k={k} P={P} seed={seed} T={H['T']} w={H['w']}: {n} two-position wheel pairs checked;"
              f" max load x=y {maxload['same']}, x!=y {maxload['diff']}; max rr {maxload['rr']}, max cross {maxload['cross']}")
        for cls in ("same", "diff"):
            hs = sorted((v, c) for (cc, v), c in hist.items() if cc == cls)
            print(f"    load_in - rr histogram ({'x=y' if cls == 'same' else 'x!=y'}): " + " ".join(f"{v}:{c}" for v, c in hs))
        print(f"    ({time.time() - t0:.1f}s)", file=sys.stderr)
    print(f"  total pairs {total}, formula mismatches {mism}")
    assert mism == 0
    assert total >= 10 ** 4
    return total


# ---------------------------------------------------------------- tail bounds (Lemma 2, Theorem 3)

def params(w, P):
    """mu_bar, nu_bar, pi of Lemma 2 (conditional on two fixed positions in pos)."""
    mu = w * (w - 1) / P
    nu = w * (w - 1) / (2 * (P - 1))
    pi = w / P
    return mu, nu, pi


def log_mgf(same, lam, w, P):
    """Theorem 3's bound on log E exp(lam Z) (three-factor Hoelder)."""
    mu, nu, pi = params(w, P)
    if same:
        return (2 * pi * math.expm1(15 * lam) + mu / 2 * math.expm1(36 * lam) + nu * math.expm1(3 * lam)) / 3
    return (3 * pi * math.expm1(3 * lam) + mu / 2 * math.expm1(6 * lam) + nu * math.expm1(6 * lam)) / 3


LGRID = [i / 2000 for i in range(1, 4001)]  # lambda in (0, 2]


@functools.lru_cache(maxsize=None)
def tail(same, theta, w, P):
    """Theorem 3: Pr[Z >= theta | p, p' in pos] <= min_lambda exp(-lambda theta + log_mgf)."""
    if theta <= 0:
        return 1.0
    best = 0.0
    for lam in LGRID:
        e = -lam * theta + log_mgf(same, lam, w, P)
        if e < best:
            best = e
    return math.exp(best)


def part2(PMAX):
    """Exhaustive: every P <= PMAX, 2 <= w <= P, every p < p', every (w-2)-subset of the rest."""
    print(f"== Part 2: exact tail check, every 3 <= P <= {PMAX}, 2 <= w <= P, every p < p'")
    lams = (0.01, 0.03, 0.1, 0.3)
    n_tail = n_mgf = 0
    worst = (float("inf"), None)
    for P in range(3, PMAX + 1):
        for p, pp in combinations(range(P), 2):
            rest = [q for q in range(P) if q not in (p, pp)]
            # distribution of (Z_same, Z_diff, N', r') per w, by enumerating subsets once via bitmasks
            dist = defaultdict(Counter)   # w -> Counter of (zs, zd, Np, rp)
            m = len(rest)
            for mask in range(1 << m):
                S = {p, pp}
                for i in range(m):
                    if mask >> i & 1:
                        S.add(rest[i])
                comp = components(S, p, pp)
                X1, X2, Xm, Np, rp = comp
                dist[len(S)][(formula_in(True, comp) - 5, formula_in(False, comp) - 1, Np, rp, X1 + X2, X1 + X2 + Xm)] += 1
            for w, cnt in dist.items():
                tot = sum(cnt.values())
                mu, nu, pi = params(w, P)
                # component MGF bounds (Lemma 2) at a few lambda
                for lam in lams:
                    eN = sum(c * math.exp(lam * k[2]) for k, c in cnt.items()) / tot
                    er = sum(c * math.exp(lam * k[3]) for k, c in cnt.items()) / tot
                    ex2 = sum(c * math.exp(lam * k[4]) for k, c in cnt.items()) / tot
                    ex3 = sum(c * math.exp(lam * k[5]) for k, c in cnt.items()) / tot
                    assert eN <= math.exp(mu / 2 * math.expm1(2 * lam)) * (1 + REL), (P, w, p, pp, lam)
                    assert er <= math.exp(nu * math.expm1(lam)) * (1 + REL), (P, w, p, pp, lam)
                    assert ex2 <= math.exp(2 * pi * math.expm1(lam)) * (1 + REL), (P, w, p, pp, lam)
                    assert ex3 <= math.exp(3 * pi * math.expm1(lam)) * (1 + REL), (P, w, p, pp, lam)
                    n_mgf += 4
                # Theorem 3 tails at every integer theta >= 1
                for idx, same in ((0, True), (1, False)):
                    zc = Counter()
                    for k, c in cnt.items():
                        zc[k[idx]] += c
                    zs = sorted(zc)
                    for theta in range(1, max(zs) + 1):
                        pr = Fraction(sum(c for z, c in zc.items() if z >= theta), tot)
                        b = tail(same, theta, w, P)
                        assert float(pr) <= b * (1 + REL), (P, w, p, pp, same, theta, pr, b)
                        n_tail += 1
                        if 0 < pr < 1 and b / float(pr) < worst[0]:
                            worst = (b / float(pr), (P, w, p, pp, "x=y" if same else "x!=y", theta))
    print(f"  Lemma 2 component MGF checks: {n_mgf}, 0 failures")
    print(f"  Theorem 3 tail checks (integer theta >= 1, Pr > 0 or not): {n_tail}, 0 failures")
    print(f"  smallest bound/probability ratio where 0 < Pr < 1: {worst[0]:.4f} at (P,w,p,p',class,theta) = {worst[1]}")


# ---------------------------------------------------------------- union bound (Theorem 4)

def expected_bad(w, P, theta_same, theta_diff):
    """C(w,2) * (6 tail_same + 30 tail_diff): E #bad two-position wheel pairs in one pool."""
    return math.comb(w, 2) * (6 * tail(True, theta_same, w, P) + 30 * tail(False, theta_diff, w, P))


def least_P(w, theta_same, theta_diff, target=0.5):
    """Least integer P >= w with expected_bad <= target (the bound is nonincreasing in P)."""
    if theta_same <= 0 or theta_diff <= 0:
        return None
    lo, hi = w, w
    while expected_bad(w, hi, theta_same, theta_diff) > target:
        lo, hi = hi, hi * 2
        if hi > 10 ** 13:
            return None
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if expected_bad(w, mid, theta_same, theta_diff) <= target:
            hi = mid
        else:
            lo = mid
    return hi


def part3():
    from reach_fastrefine import thresholds
    print("== Part 3: union-bound P for the two-position wheel class (one pool, h = 3)")
    print("  E#bad <= C(w,2) (6 Pr[Z_same >= T - 5 - r0 - c0] + 30 Pr[Z_diff >= T - 1 - r0 - c0]) <= 1/2")
    print("  r0 = budget for rr(delta) (DENSITY4_WR B1: <= 20), c0 = budget for the cross-pool term")
    acc = {6: (4608, 4608, 9216, 9216), 8: (8192, 65536, 32768), 10: (12800, 51200, 204800)}
    print("  | L | T | w | accepted P in DENSITY4_RANDOM (k = 1, 2, 4[, 8]) | P, r0=0 c0=0 | P, r0=20 c0=0 | P, r0=20 c0=T/2 |")
    for L in (4, 5, 6, 8, 10):
        T = thresholds(L, "ordinary")[3]
        w = T - 3
        out = []
        for r0, c0 in ((0, 0), (20, 0), (20, T // 2)):
            P = least_P(w, T - 5 - r0 - c0, T - 1 - r0 - c0)
            out.append("-" if P is None else f"{P} ({P / T:.1f}T)")
        print(f"  | {L} | {T} | {w} | {', '.join(map(str, acc.get(L, ('-',))))} | " + " | ".join(out) + " |")
    print("  large T (r0 = 20, c0 = 0, theta = T - 25 and T - 21), P = A*T:")
    for L in (20, 40, 80, 160):
        T = L * L
        w = T - 3
        P = least_P(w, T - 25, T - 21)
        print(f"    L={L} T={T}: least P = {P} = {P / T:.2f} T")
    for A in (36, 100):
        for T in (400, 1600, 6400):
            w = T - 3
            eb = expected_bad(w, A * T, T - 25, T - 21)
            print(f"    P = {A}T, T = {T}: E#bad <= {eb:.3e}")


def part4():
    """Theorem 4(b): explicit constants at lambda = 1/36, P >= 36T, h = 3 (w = T - 3), r0 = 20, c0 = 0."""
    print("== Part 4: Theorem 4(b) constants (lambda = 1/36, P >= 36T, T >= 1000)")
    e = math.exp
    a_s = (2 * (e(15 / 36) - 1) / 36) / 3                     # pi term, pi <= 1/36
    b_s = ((e(1) - 1) / 72 + 1.001 * (e(3 / 36) - 1) / 72) / 3  # mu_bar/2 <= T/72, nu_bar <= 1.001 T/72
    a_d = (3 * (e(3 / 36) - 1) / 36) / 3
    b_d = ((1 + 1.001) / 72 * (e(6 / 36) - 1)) / 3
    cs, ks = 25 / 36 + a_s, 1 / 36 - b_s                        # Pr[Z_same >= T-25] <= exp(cs - ks T)
    cd, kd = 21 / 36 + a_d, 1 / 36 - b_d
    print(f"  Pr[Z_same >= T-25] <= exp({cs:.6f} - {ks:.6f} T);  Pr[Z_diff >= T-21] <= exp({cd:.6f} - {kd:.6f} T)")
    assert kd >= ks and cd <= cs
    g = lambda T: ks * T - cs - math.log(36 * T * T / 2)       # E#bad <= 18 T^2 exp(cs - ks T) = exp(-g)
    assert 2 / ks < 1000 and g(1000) > math.log(2)
    print(f"  g(T) = {ks:.6f} T - {cs:.6f} - ln(18 T^2): g increasing for T > {2 / ks:.1f}, g(1000) = {g(1000):.4f} > ln 2")
    # k pools at once: k E#bad <= k exp(-g) <= 1/2 iff g >= ln(2k); g' >= ks - 2/1000 for T >= 1000
    slope = ks - 2 / 1000
    assert slope > 0.0174
    print(f"  k pools: g'(T) >= {slope:.6f} for T >= 1000, so g(T) >= ln(2k) once T >= 1000 + ln(k)/0.0174 (<= 1000 + 58 ln k)")
    for T in (1000, 1600, 6400):
        w = T - 3
        assert expected_bad(w, 36 * T, T - 25, T - 21) <= 18 * T * T * math.exp(cs - ks * T) * (1 + 1e-9)
        print(f"    T={T}: numeric E#bad at P=36T {expected_bad(w, 36 * T, T - 25, T - 21):.3e} <= closed form {18 * T * T * math.exp(cs - ks * T):.3e}")


def part5():
    """Simultaneous union bound over the k pools: sum of k per-pool bounds <= 1/2, i.e. per pool <= 1/(2k)."""
    from reach_fastrefine import thresholds
    print("== Part 5: simultaneous union bound over all k pools (within-pool loads only, h = 3, r0 = 20, c0 = 0)")
    print("  k * C(w,2) (6 Pr[Z_same >= T - 25] + 30 Pr[Z_diff >= T - 21]) <= 1/2; least integer P on the lambda grid")
    for L in (8, 10):
        T = thresholds(L, "ordinary")[3]
        w = T - 3
        P1 = least_P(w, T - 25, T - 21)
        for k in (1, 2, 4, 8):
            P = least_P(w, T - 25, T - 21, target=0.5 / k)
            print(f"  L={L} T={T} k={k}: least P = {P} ({P / T:.1f}T); "
                  f"k * per-pool bound at the one-pool P={P1}: {k * expected_bad(w, P1, T - 25, T - 21):.5f}")
    for T in (1600, 6400):
        w = T - 3
        out = [f"k={k}: {least_P(w, T - 25, T - 21, target=0.5 / k) / T:.2f}T" for k in (1, 4, 16, 64)]
        print(f"  T={T}: " + ", ".join(out))


def main():
    t0 = time.time()
    part1([(6, 1, 576, 1), (6, 1, 1152, 1), (6, 1, 4608, 1), (6, 2, 4608, 1), (8, 1, 2048, 1),
           (8, 1, 8192, 1), (10, 1, 3200, 1)])
    part2(12)
    part3()
    part4()
    part5()
    print(f"[time] {time.time() - t0:.1f}s  rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024} MB",
          file=sys.stderr)


if __name__ == "__main__":
    main()
