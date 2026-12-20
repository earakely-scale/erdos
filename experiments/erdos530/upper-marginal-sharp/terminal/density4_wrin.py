#!/usr/bin/env python3
"""DENSITY4_WRIN (Erdős #530, BOUND part P6o): within-pool load of wheel–region pairs.

A wheel–region pair of pool j is pi = {r, x}: r a region site, x = omega + sigma*p + D[a] a wheel site
(p in pos_j). DENSITY4_WRIN.md, Proposition 1: the within-pool four-sets through pi are exactly the
sets {r, r', x, x'} (r' region, x' wheel, r' != r, x' != x) with |x' - x| = |r' - r|, so

  load_in(pi) = F + Y,
  F = #{(r', s) : r' != r, s = +-1, g = |r' - r| <= S, D[a] + s*g in D}                 (in {0, 1})
  Y = sum_{q != p} c_q [q in pos],
  c_q = #{(r', s) : g = |r'-r| = sigma*Delta + e, |e| <= S, Delta >= 1, q = p + s*Delta,
                    D[a] + s*e in D}                                                    (<= 12)

Part 1 checks this against a direct within-pool four-set count (additive_quads of
density4_random's hosts, imported unchanged) on every wheel–region pair of several hosts, and the
side facts F <= 1, c_q <= 12, F + sum c_q <= 2(n_R - 1).
Part 2 checks the tail bound (Lemma 2) exactly: on every distinct in-range (0 <= q < P) weight multiset met in Part 1
(exact law of Y under a uniform (w-1)-subset of the other P-1 points), and exhaustively on a small
grid of weight multisets.
Part 3 evaluates the union-bound P of Theorem 3 on DENSITY4_RANDOM's (L, k) rows, h = 3.

  python3 -IB density4_wrin.py > density4_wrin.log
stdlib only (+ the repo modules density4_random imports); run with assertions on.
"""
import math
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]


# ---------------------------------------------------------------- Proposition 1

def split(g, S):
    """g = sigma*Delta + e with |e| <= S, sigma = 2S+1 (unique)."""
    sigma = 2 * S + 1
    Delta = (g + S) // sigma
    e = g - sigma * Delta
    assert -S <= e <= S
    return Delta, e


def formula(reg, D, p, a, r):
    """(F, c) with c = {q: c_q} for the pair (region site r, wheel site at position p, label a)."""
    S = D[-1]
    Dset = set(D)
    d = D[a]
    F, c = 0, Counter()
    for r2 in reg:
        if r2 == r:
            continue
        g = abs(r2 - r)
        Delta, e = split(g, S)
        for s in (1, -1):
            if Delta == 0:
                F += (d + s * g) in Dset
            elif (d + s * e) in Dset:
                c[p + s * Delta] += 1
    return F, c


def part1(rows):
    from density4_random import make_host
    from reach_fastrefine import additive_quads
    print("== Part 1: Proposition 1 against the within-pool four-set count (density4_random, unchanged)")
    multisets = Counter()
    tot = 0
    for (L, k, P, seed) in rows:
        t0 = time.time()
        H = make_host(L, "ordinary", k, 3, P, seed)
        T, w = H["T"], H["w"]
        npairs = mism = 0
        maxF = maxc = maxload = 0
        hist = Counter()
        Fone = 0
        for b, blk in enumerate(H["blocks"]):
            D = H["labels"][b]
            S = D[-1]
            sigma = 2 * S + 1
            kind = {v: H["kind"][v] for v in blk}
            reg = sorted(v for v in blk if kind[v][0] != "wheel")
            wheel = sorted(v for v in blk if kind[v][0] == "wheel")
            assert len(reg) == 20 * (H["hh"] + 1)
            nR = len(reg)
            pos = sorted({kind[v][2] for v in wheel})
            assert len(pos) == w
            Dset = set(D)
            lab = {}
            # label of each wheel site: wheel rows are sh + omega + sigma*p + D[a]; omega common to the pool
            om = min(wheel) - sigma * pos[0]          # = sh + omega (D[0] = 0)
            for v in wheel:
                p = kind[v][2]
                a = D.index(v - om - sigma * p)
                lab[v] = (p, a)
            assert max(reg) < min(wheel) and min(wheel) - max(reg) > max(reg) - min(reg)
            # marks: endpoints and lengths, for the F = 1 characterisation
            markend = {}
            for (u, v) in H["marks"]:
                if u in kind:
                    markend[u] = markend[v] = v - u
            # direct count
            direct = Counter()
            for q4 in additive_quads(blk):
                ws = [v for v in q4 if kind[v][0] == "wheel"]
                rs = [v for v in q4 if kind[v][0] != "wheel"]
                for x in ws:
                    for r in rs:
                        direct[(r, x)] += 1
            for r in reg:
                for x in wheel:
                    p, a = lab[x]
                    F, c = formula(reg, D, p, a, r)
                    Y = sum(cq for q, cq in c.items() if q in pos)
                    assert p not in c
                    ld = direct.get((r, x), 0)
                    npairs += 1
                    if F + Y != ld:
                        mism += 1
                    # side facts
                    assert F <= 1
                    exp1 = int(r in markend and (D[a] + markend[r] in Dset or D[a] - markend[r] in Dset))
                    assert F == exp1, (F, exp1)
                    Fone += F
                    assert not c or max(c.values()) <= 12
                    assert F + sum(c.values()) <= 2 * (nR - 1)
                    maxF = max(maxF, F)
                    maxc = max(maxc, max(c.values(), default=0))
                    maxload = max(maxload, ld)
                    hist[ld] += 1
                    # the conditional law of Y only involves q in range: q < 0 or q >= P is never in pos
                    inr = tuple(sorted(cq for q, cq in c.items() if 0 <= q < P))
                    if inr:
                        multisets[(P, w, inr)] += 1
        tot += npairs
        print(f"  L={L} k={k} P={P} seed={seed} T={T} w={w}: {npairs} wheel-region pairs, {mism} mismatches; "
              f"max within-pool load {maxload}, pairs with F=1: {Fone}, max c_q {maxc}")
        print("    load histogram: " + " ".join(f"{v}:{n}" for v, n in sorted(hist.items())))
        print(f"  time L={L} k={k} P={P}: {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
        assert mism == 0
    print(f"  total {tot} pairs, 0 mismatches")
    return multisets


# ---------------------------------------------------------------- Lemma 2 (tail), exact checks

def law(weights, n, m):
    """Exact law of sum of weights[i]*X_i, X = indicators of a uniform m-subset of n points,
    `weights` the nonzero weights (len <= n). Returns {value: Fraction}."""
    z = n - len(weights)
    # dp[j][s] = number of ways to pick j of the weighted points with weight sum s
    dp = [Counter() for _ in range(len(weights) + 1)]
    dp[0][0] = 1
    for i, cw in enumerate(weights):
        for j in range(i, -1, -1):
            for s, cnt in list(dp[j].items()):
                dp[j + 1][s + cw] += cnt
    tot = math.comb(n, m)
    out = Counter()
    for j in range(len(weights) + 1):
        if m - j < 0 or m - j > z:
            continue
        f = math.comb(z, m - j)
        for s, cnt in dp[j].items():
            out[s] += cnt * f
    assert sum(out.values()) == tot
    return {s: Fraction(v, tot) for s, v in out.items()}


def bound(mu, t, cmax):
    """Lemma 2: Pr[Y >= t] <= exp(-mu/c) (e mu / t)^(t/c), t >= mu > 0."""
    return math.exp(-(mu - t + t * math.log(t / mu)) / cmax)


def check_law(weights, n, m, stats):
    if not weights or m == 0:
        return
    lw = law(weights, n, m)
    mu = Fraction(m, n) * sum(weights)
    assert sum(s * pr for s, pr in lw.items()) == mu
    cmax = max(weights)
    mf = float(mu)
    tail = Fraction(0)
    for t in sorted(lw, reverse=True):
        tail += lw[t]
        if t >= mu and t >= 1:
            b = bound(mf, t, cmax)
            stats["checks"] += 1
            if float(tail) > b * (1 + 1e-12):
                stats["fail"] += 1
            elif 0 < tail < 1 and t > mu:
                rt = b / float(tail)
                if rt < stats["best"][0]:
                    stats["best"] = (rt, n, m, tuple(weights), t)


def part2(multisets, PMAX):
    print("== Part 2: Lemma 2 checked on exact laws")
    st = dict(checks=0, fail=0, best=(math.inf,))
    for (P, w, ws) in sorted(multisets):
        check_law(list(ws), P - 1, w - 1, st)
    print(f"  (a) the {len(multisets)} distinct (P, w, c-multiset) of Part 1, conditional on p in pos: "
          f"{st['checks']} tail checks, {st['fail']} failures; tightest bound/prob {st['best'][0]:.4f}")
    assert st["fail"] == 0
    st = dict(checks=0, fail=0, best=(math.inf,))
    VALS = (1, 2, 3, 6, 12)
    nvec = 0
    for n in range(1, PMAX):
        for nz in range(1, n + 1):
            for ws in combinations_with_replacement(VALS, nz):
                nvec += 1
                for m in range(1, n + 1):
                    check_law(list(ws), n, m, st)
    b = st["best"]
    print(f"  (b) exhaustive grid: n = P-1 <= {PMAX - 1} other points, every m = w-1, every multiset of "
          f"nonzero weights from {VALS} ({nvec} multisets): {st['checks']} tail checks, {st['fail']} failures; "
          f"tightest bound/prob {b[0]:.4f} at n={b[1]} m={b[2]} weights={b[3]} t={b[4]}")
    assert st["fail"] == 0


# ---------------------------------------------------------------- Theorem 3 (union bound)

def least_P(T, h, k, theta, cmax=12):
    """Least P with 6kwn_R * Pr-bound <= 1/2 (Chernoff form), using mu_bar = 2(n_R-1)(w-1)/(P-1)."""
    w, nR = T - h, 20 * (h + 1)
    N = 6 * k * w * nR
    A = 2 * (nR - 1) * (w - 1)                     # mu_bar * (P - 1)
    # Chernoff: (e mu/theta)^(theta/c) <= 1/(2N)  <=>  mu <= theta/e * (2N)^(-c/theta)
    Pc = A / (theta / math.e * (2 * N) ** (-cmax / theta)) + 1
    Pm = 2 * N * A / theta + 1                     # Markov
    return max(w, math.ceil(min(Pc, Pm)))


def part3():
    print("== Part 3: union-bound P of Theorem 3 (h = 3, n_R = 80), formula only")
    print("  theta = room for Y; the class needs F + Y + cross <= T - 1 with F <= 1")
    for L in (6, 8, 10, 16, 32, 64):
        T = L * L
        for k in (1, 2, 4, 8):
            row = []
            for name, theta in (("T-2", T - 2), ("T/2", T // 2)):
                P = least_P(T, 3, k, theta)
                row.append(f"theta={name}: P>={P} (P/T={P / T:.2f})")
            print(f"  L={L} T={T} k={k}: " + "; ".join(row))


def main():
    t0 = time.time()
    rows = [(6, 1, 576, 1), (6, 1, 4608, 1), (6, 2, 4608, 1), (6, 4, 9216, 1),
            (8, 1, 2048, 1), (8, 2, 65536, 1), (10, 1, 3200, 1)]
    ms = part1(rows)
    part2(ms, 11)
    part3()
    print(f"total time {time.time() - t0:.0f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
