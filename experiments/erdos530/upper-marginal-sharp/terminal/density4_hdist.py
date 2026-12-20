#!/usr/bin/env python3
"""DENSITY4_HDIST (Erdős #530, BOUND part P6p): the distribution of H(pi) over the wheel pairs that
actually occur in DENSITY4_RANDOM's layouts, and Theorem 3's sum-form P (DENSITY4_TAIL [open]).

For a wheel pair pi of pool j with difference delta > 0 and each other pool j' (ruler D', S', slot
s' = 2S'+1), write delta = s'*Delta + e with |e| <= S' (DENSITY4_PROOF Lemma 3). Then
  m_j'(e) = 6 if e == 0, 1 if |e| in diff(D'), 0 otherwise, and ww_j'(delta) = m_j'(e) N_j'(Delta).
H(pi) = sum over j' != j with Delta >= 1 of m_j'(e) = h1 + 6 h6 (DENSITY4_TAIL Step 3).
Pools with Delta = 0 and m > 0 (delta in diff(D')) are the Delta=0 event, counted separately.

Layouts: density4_random.make_host (imported unchanged) at the chosen (L, k, h=3, P) rows of
density4_random.log, layout seed 1; the labels are asserted equal to the logged ones.
Every wheel pair of every pool is enumerated through its position gap g and label pair (d, d').

Per pair, the bound on Pr[L'(pi) >= theta] (theta = T/2) is
  b(h1, h6) = min(1, mubar*H/theta, min_lambda exp(-lambda theta + mubar/2 [h1(e^{2l}-1) + h6(e^{12l}-1)]))
with mubar = w(w-1)/P (DENSITY4_TAIL Lemmas 2-3; the inner min is over a fine lambda grid plus golden
search, so it is an upper bound on the true min and still a valid bound). Reported per row:
  * P_sum: the least P with sum_pi b <= 1/2, with the H distribution of the row's layout held fixed;
  * P_grid: the least P = T*2^i (4 <= i < 24) whose own layout (rebuilt at that P) has sum <= 1/2;
  * P_worst: DENSITY4_TAIL's worst-case P (H = 6(k-1), min of Markov and Chernoff), checked
    against density4_tail.log, and the same 18kw^2-pair bound with the optimised MGF at h6 = k-1;
  * P_meas: the P that DENSITY4_RANDOM's search accepted.
Also per row: the realised cross-pool ww load L'(pi) = sum_{j'!=j} ww_j'(delta) of every wheel pair
at P_meas (max, where, and how many pairs reach theta).
Spot check: for 40 seeded random pairs per row, ww_j'(delta) is counted directly from the wheel sites
and asserted equal to m_j'(e) N_j'(Delta) for every j' != j.
stdlib only; run with python3 -IB and assertions on.
"""
import math
import re
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import density4_random as d4r  # noqa: E402

ROWS_ALL = [  # (L, k, P accepted by DENSITY4_RANDOM), h = 3, ordinary table, layout seed 1
    (6, 2, 4608), (6, 4, 9216), (6, 8, 9216),
    (8, 2, 65536), (8, 4, 32768),
    (10, 2, 51200), (10, 4, 204800),
]
HH = 3
ROWS = ROWS_ALL if len(sys.argv) < 2 else [r for r in ROWS_ALL if (r[0], r[1]) == (int(sys.argv[1]), int(sys.argv[2]))]
N_SPOT = 40


def logged_labels():
    out, cur = {}, None
    for line in (HERE / "density4_random.log").read_text().splitlines():
        m = re.match(r"random L=(\d+) table=ordinary k=(\d+)", line)
        if m:
            cur = (int(m.group(1)), int(m.group(2)))
        m = re.match(r"\s+labels=(.*)$", line)
        if m:
            out[cur] = eval(m.group(1), {"__builtins__": {}})
    return out


def tail_table():
    out = {}
    for line in (HERE / "density4_tail.log").read_text().splitlines():
        f = line.split()
        if len(f) == 8 and f[0].isdigit():
            out[(int(f[0]), int(f[3]))] = (float(f[5]), float(f[6]))
    return out


def pools_of(H):
    """Per pool: ruler D, S, slot, positions (relative; only differences matter), wheel sites."""
    k = H["k"]
    rows = [[] for _ in range(k)]
    for r in H["rows"]:
        rows[H["kind"][r[0]][1]].append(r)
    out = []
    for b in range(k):
        D = H["labels"][b]
        S = D[-1]
        slot = 2 * S + 1
        rs = sorted(rows[b])
        base = rs[0][0]
        pos = []
        for r in rs:
            assert tuple(x - r[0] for x in r) == tuple(D)
            assert (r[0] - base) % slot == 0
            pos.append((r[0] - base) // slot)
        assert len(pos) == H["w"]
        sites = sorted(x for r in rs for x in r)
        out.append(dict(D=D, S=S, slot=slot, pos=pos, posset=set(pos), sites=sites,
                        siteset=set(sites), diff=d4r.diffs(D)))
    return out


def decompose(delta, pl):
    S, s = pl["S"], pl["slot"]
    e = (delta + S) % s - S
    Dl = (delta - e) // s
    if e == 0:
        m = 6
    elif abs(e) in pl["diff"]:
        m = 1
    else:
        m = 0
    return Dl, e, m


def pair_stats(pools, j):
    """Counter over all wheel pairs of pool j: (h1, h6, same_position) -> count; Delta=0 events."""
    pl = pools[j]
    D, s = pl["D"], pl["slot"]
    gaps = Counter(b - a for a, b in combinations(pl["pos"], 2))
    others = [pools[i] for i in range(len(pools)) if i != j]
    cnt = Counter()
    gap0 = 0
    items = [(0, 1, D[y] - D[x]) for x, y in combinations(range(6), 2)]  # same position, d' > d
    for g, c in gaps.items():
        for x in D:
            for y in D:
                items.append((g, c, s * g + y - x))
    for g, c, delta in items:
        assert delta > 0
        h1 = h6 = 0
        mult = c if g else pl["w_same"]
        for q in others:
            Dl, e, m = decompose(delta, q)
            if Dl >= 1:
                if m == 6:
                    h6 += 1
                elif m == 1:
                    h1 += 1
            elif m:
                gap0 += mult
        cnt[(h1, h6, g == 0)] += mult
    return cnt, gap0


def spot_check(pools, rng, n):
    """Direct count of ww_j'(delta) from the wheel sites against m N(Delta)."""
    lines = []
    for _ in range(n):
        j = rng.randrange(len(pools))
        u, v = sorted(rng.sample(pools[j]["sites"], 2))
        delta = v - u
        parts = []
        h1 = h6 = 0
        for i, q in enumerate(pools):
            if i == j:
                continue
            direct = sum(1 for x in q["sites"] if x + delta in q["siteset"])
            Dl, e, m = decompose(delta, q)
            N = sum(1 for p in q["pos"] if p + Dl in q["posset"]) if Dl >= 1 else None
            if Dl >= 1:
                assert direct == m * N, (j, i, delta, direct, m, N)
                h1 += m == 1
                h6 += m == 6
            else:
                # Delta = 0: only e > 0 counts, one pair per wheel (DENSITY4_PROOF Lemma 3)
                assert direct == (len(q["pos"]) if (e > 0 and m == 1) else 0), (j, i, delta, direct)
            parts.append(f"j'={i}:(Delta={Dl},e={e},m={m},ww={direct})")
        lines.append(f"    pool {j} pair ({u},{v}) delta={delta} h1={h1} h6={h6} H={h1 + 6 * h6} | " + " ".join(parts))
    return lines


_bcache = {}


def log_b(h1, h6, mubar, theta):
    """log of min(1, Markov, optimised MGF) for one pair."""
    if h1 == 0 and h6 == 0:
        return -math.inf
    key = (h1, h6, mubar, theta)
    if key in _bcache:
        return _bcache[key]
    Hh = h1 + 6 * h6
    best = min(0.0, math.log(mubar * Hh / theta))

    def f(l):
        return -l * theta + mubar / 2 * (h1 * math.expm1(2 * l) + h6 * math.expm1(12 * l))
    lo, hi = 0.0, 20.0
    grid = [hi * i / 400 for i in range(401)]
    vals = [f(l) for l in grid]
    i = min(range(401), key=vals.__getitem__)
    a, c = grid[max(0, i - 1)], grid[min(400, i + 1)]
    g = (math.sqrt(5) - 1) / 2
    for _ in range(100):
        x1, x2 = c - g * (c - a), a + g * (c - a)
        if f(x1) < f(x2):
            c = x2
        else:
            a = x1
    best = min(best, vals[i], f((a + c) / 2))
    _bcache[key] = best
    return best


def union_sum(dist, w, P, theta):
    mubar = w * (w - 1) / P
    return sum(c * math.exp(log_b(h1, h6, mubar, theta)) for (h1, h6), c in dist.items())


def least_P(dist, w, theta):
    """Least real P (to 4 significant figures) with union_sum <= 1/2; the sum is nonincreasing in P."""
    lo, hi = 1.0, 1e18
    if union_sum(dist, w, hi, theta) > 0.5:
        return math.inf
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if union_sum(dist, w, mid, theta) <= 0.5:
            hi = mid
        else:
            lo = mid
        if hi / lo < 1 + 1e-6:
            break
    return hi


def row_dist(L, k, P):
    H = d4r.make_host(L, "ordinary", k, HH, P, 1)
    pools = pools_of(H)
    for pl in pools:
        pl["w_same"] = len(pl["pos"])
    dist = Counter()
    g0 = 0
    for j in range(k):
        c, z = pair_stats(pools, j)
        dist.update(c)
        g0 += z
    return H, pools, dist, g0


def realised_max_load(pools, theta):
    """Realised cross-pool ww load L'(pi) = sum_{j' != j} ww_j'(delta) over every wheel pair: max, argmax, #pairs >= theta."""
    cnts = [Counter(b - a for a, b in combinations(q["sites"], 2)) for q in pools]
    best, arg, nge = 0, None, 0
    for j, p in enumerate(pools):
        for a, b in combinations(p["sites"], 2):
            lp = sum(c[b - a] for jj, c in enumerate(cnts) if jj != j)
            nge += lp >= theta
            if lp > best:
                best, arg = lp, (j, a, b, b - a)
    return best, arg, nge


def main():
    t0 = time.time()
    labs = logged_labels()
    ttab = tail_table()
    print("== DENSITY4_HDIST: H(pi) over every wheel pair of DENSITY4_RANDOM's chosen layouts (h=3, seed 1) ==")
    print("theta = T/2; mubar = w(w-1)/P; b = min(1, Markov, optimised MGF per (h1,h6)); sums over all pairs of all pools")
    summary = []
    for L, k, Pm in ROWS:
        H, pools, dist, g0 = row_dist(L, k, Pm)
        assert H["labels"] == labs[(L, k)], (L, k)
        T, w = H["T"], H["w"]
        theta = T / 2
        npairs = sum(dist.values())
        assert npairs == k * math.comb(6 * w, 2)
        print()
        print(f"-- L={L} k={k} T={T} w={w} P_meas={Pm} labels match density4_random.log: True")
        print(f"   wheel pairs: {npairs} = k*C(6w,2); Delta=0 (pool,pair) incidences, excluded from H: {g0}")
        for same in (True, False):
            sub = Counter()
            for (h1, h6, s), c in dist.items():
                if s == same:
                    sub[(h1, h6)] += c
            n = sum(sub.values())
            hist = Counter()
            for (h1, h6), c in sub.items():
                hist[h1 + 6 * h6] += c
            mean = sum(hh * c for hh, c in hist.items()) / n
            mx = max(hist)
            f6 = sum(c for (h1, h6), c in sub.items() if h6 > 0) / n
            print(f"   {'same-position' if same else 'two-position '} pairs {n}: mean H {mean:.4f}, max H {mx}, "
                  f"fraction h6>0 {f6:.6f}")
            print("     H histogram: " + " ".join(f"{hh}:{hist[hh]}" for hh in sorted(hist)))
            print("     (h1,h6) counts: " + " ".join(f"({a},{b}):{sub[(a, b)]}" for a, b in sorted(sub)))
        full = Counter()
        for (h1, h6, s), c in dist.items():
            full[(h1, h6)] += c
        n6 = sum(c for (h1, h6), c in full.items() if h6 > 0)
        h6max = max(h6 for (h1, h6) in full)
        s_meas = union_sum(full, w, Pm, theta)
        Psum = least_P(full, w, theta)
        # worst case as in DENSITY4_TAIL (H = 6(k-1), 18kw^2 pairs, P >= ... formula)
        Hw = 6 * (k - 1)
        n = 36 * k * w * w
        pm = n * w * (w - 1) * Hw / theta
        pc = math.e * w * (w - 1) * Hw / theta * n ** (12 / theta)
        pworst = min(pm, pc)
        tm, tc = ttab[(L, k)]
        assert abs(pm / T / tm - 1) < 1e-3 and abs(pc / T / tc - 1) < 1e-3, (L, k, pm / T, tm, pc / T, tc)
        Pwopt = least_P(Counter({(0, k - 1): 18 * k * w * w}), w, theta)
        # self-consistent grid: rebuild the layout at each P = T*2^i
        pg = None
        grid_line = []
        for i in range(4, 24):
            P = T << i
            if pg is not None:
                break
            dP = Counter()
            if P == Pm:
                dP = full
            else:
                _, _, dd, _ = row_dist(L, k, P)
                for (h1, h6, s), c in dd.items():
                    dP[(h1, h6)] += c
            sP = union_sum(dP, w, P, theta)
            grid_line.append(f"{P}:{sP:.3g}")
            if pg is None and sP <= 0.5:
                pg = P
        print(f"   pairs with h6>0: {n6} ({n6 / npairs:.6f}); max h6 on a pair: {h6max}")
        lmax, larg, lge = realised_max_load(pools, theta)
        print(f"   realised cross-pool ww load L'(pi) at P_meas: max {lmax} at (pool, a, b, delta) = {larg}; "
              f"pairs with L' >= theta: {lge}")
        z = Counter({x: c for x, c in full.items() if x[1] == 0})
        Pz = least_P(z, w, theta)
        print(f"   union sum at P_meas: {s_meas:.4g}; share of it from pairs with h6=0: {union_sum(z, w, Pm, theta) / s_meas:.3e}; "
              f"least P/T for the h6=0 pairs alone (fixed dist): {Pz / T:.4g}")
        print("   union sum on the grid P=T*2^i (layout rebuilt at each P): " + " ".join(grid_line))
        print(f"   P_sum/T (fixed dist) {Psum / T:.4g} | P_grid/T {pg / T if pg else 'none'} | "
              f"P_worst/T {pworst / T:.4g} (Markov {pm / T:.4g}, Chernoff {pc / T:.4g}; = density4_tail.log) | "
              f"P_worst,optMGF/T {Pwopt / T:.4g} | P_meas/T {Pm / T:.4g}")
        print("   spot checks (ww_j'(delta) counted from the sites == m N(Delta), asserted):")
        for ln in spot_check(pools, Random(f"hdist:{L}:{k}"), N_SPOT):
            print(ln)
        summary.append((L, k, T, Pz / T, n6 / npairs, Psum / T, pg / T if pg else None, pworst / T, Pwopt / T, Pm / T))
        print(f"row L={L} k={k} done {time.time() - t0:.0f} s", file=sys.stderr, flush=True)
    print()
    print("== summary (P/T) ==")
    print(f"{'L':>3} {'k':>3} {'frac h6>0':>10} {'P_sum,h6=0':>11} {'P_sum':>9} {'P_grid':>7} {'P_worst':>10} {'P_w,optMGF':>11} {'P_meas':>7}")
    for L, k, T, pz, f6, ps, pg, pw, pwo, pm in summary:
        print(f"{L:>3} {k:>3} {f6:>10.6f} {pz:>11.4g} {ps:>9.4g} {str(pg):>7} {pw:>10.4g} {pwo:>11.4g} {pm:>7.4g}")
    print(f"done {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
