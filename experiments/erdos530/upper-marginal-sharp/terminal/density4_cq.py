#!/usr/bin/env python3
"""DENSITY4_CQ (Erdős #530, BOUND part P6α): the within-pool wheel–region weights c_q are <= 2.

DENSITY4_WRIN.md writes the within-pool load of a wheel–region pair {r, omega + sigma*p + d} as
F + Y, Y = sum_q c_q [q in pos], and proves c_q <= 12. DENSITY4_CQ.md, Theorem 1, proves c_q <= 2
for every pool built by make_pool / make_pool_fixed (any S, any h >= 0 (h = 0: Theorem 1'), any ruler D, any region A
Sidon with doubles).

Part 1 builds pools (the 7 WRIN hosts, rebuilt by density4_wr.layout_logged and asserted equal to
density4_random.make_host's blocks; greedy L=6 P=9216 k=2..16 (every integer); h=0 hosts and pools; 3 extra layout seeds of each; random
pools with other h and S) and, for every wheel–region pair, computes every c_q twice: by
density4_wrin.formula (imported unchanged) and directly as |Reg ∩ (r+G)| + |Reg ∩ (r-G)|,
G = sigma*Delta + s*(D - d) (Lemma 2 of the note). It asserts they agree, asserts the hypotheses
(H1)-(H4) the proof uses, and asserts c_q <= 2. It logs the histogram of c_q over (pair, q) with q in
range (0 <= q < P) and of max_q c_q over pairs.
Part 2 recomputes WRIN's Part 3 P/T table with c = 2 next to c = 12 (density4_wrin.least_P, unchanged
code path), and the least T (real theta = T/2, T >= 5) from which on every P >= w works (Corollary 4 analogue).

  python3 -IB density4_cq.py > density4_cq.log
stdlib only (+ the repo modules imported); run with assertions on. Times go to stderr.
"""
import math
import sys
import time
from collections import Counter
from random import Random
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]

import density4_random as d4
import density4_wr as wr
from density4_wrin import formula, split, least_P


def sidon_doubles(X):
    return len({a + b for a in X for b in X}) == len(X) * (len(X) + 1) // 2


def check_hyp(pl):
    """(H1)-(H4) of DENSITY4_CQ.md on one pool dict of make_pool_fixed."""
    D, S, B, A, L = pl["D"], pl["S"], pl["B"], pl["A"], pl["lengths"]
    s, c, Rr, hh = pl["step"], pl["c"], pl["Rr"], pl["hh"]
    assert D[0] == 0 and D[-1] == S and len(set(D)) == len(D)
    assert len(B) == hh + 1 and B[0] == 0 and sorted(B) == B and sidon_doubles(B)               # (H3)
    assert s == S + 1 and c == s * B[-1]
    assert all(1 <= l <= S for l in L)
    if hh >= 1:
        assert Rr > 3 * S + 3 * c                                                                 # (H2)
    else:
        assert B == [0] and c == 0 and Rr == 2 * S + 1                                            # (H0)
    assert sidon_doubles(A)                                                                       # (H4)
    reg = []
    for e, l in enumerate(L):                                                                     # (H1)
        u = Rr * A[e] + c
        reg += [u - s * b for b in B] + [u + l + s * b for b in B]
    assert sorted(reg) == sorted(pl["region"])


def direct_c(reg_set, D, S, p, d, r, q):
    """c_q = |Reg ∩ (r+G)| + |Reg ∩ (r-G)|, G = sigma*Delta + s*(D - d), s = sign(q - p), Delta = |q-p|."""
    if q == p:
        return 0
    sg = 1 if q > p else -1
    Delta = abs(q - p)
    sigma = 2 * S + 1
    G = [sigma * Delta + sg * (dd - d) for dd in D]
    return sum((r + g) in reg_set for g in G) + sum((r - g) in reg_set for g in G)


def scan(name, pools, stats):
    t0 = time.time()
    hist_q, hist_max = Counter(), Counter()
    npairs = nq = 0
    for pl in pools:
        check_hyp(pl)
        D, S, P = pl["D"], pl["S"], pl["P"]
        reg = sorted(pl["region"])
        rs = set(reg)
        pos = pl["pos"]
        for r in reg:
            for a, d in enumerate(D):
                # c_q depends on p only through the shift q - p (DENSITY4_WRIN Prop. 1)
                _, c0 = formula(reg, D, 0, a, r)
                for qq, cq in c0.items():
                    assert cq == direct_c(rs, D, S, 0, d, r, qq), (name, r, d, qq)
                    assert cq <= 2, (name, r, d, qq, cq)                   # Theorem 1
                m0 = max(c0.values(), default=0)
                stats["max"] = max(stats["max"], m0)
                for p in pos:
                    npairs += 1
                    inr = [cq for qq, cq in c0.items() if 0 <= p + qq < P]
                    for cq in inr:
                        hist_q[cq] += 1
                    nq += len(inr)
                    hist_max[max(inr, default=0)] += 1
    stats["pairs"] += npairs
    print(f"  {name}: {len(pools)} pools, {npairs} wheel-region pairs, {nq} in-range nonzero c_q; "
          f"max c_q {max(hist_q, default=0)}")
    print("    c_q histogram (pair, in-range q): " + " ".join(f"{v}:{n}" for v, n in sorted(hist_q.items())))
    print("    max_q c_q per pair:               " + " ".join(f"{v}:{n}" for v, n in sorted(hist_max.items())))
    print(f"  time {name}: {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


WRIN_ROWS = [(6, 1, 576), (6, 1, 4608), (6, 2, 4608), (6, 4, 9216), (8, 1, 2048), (8, 2, 65536), (10, 1, 3200)]


def wrin_pools(L, k, P, seed, hh=3):
    """WRIN's host (density4_random.make_host) as make_pool_fixed dicts; asserts equality."""
    pools, T = wr.layout_logged(L, "ordinary", k, hh, P, seed)
    H = d4.make_host(L, "ordinary", k, hh, P, seed)
    for b, (pl, blk) in enumerate(zip(pools, H["blocks"])):
        assert pl["D"] == H["labels"][b]
        reg = sorted(v for v in blk if H["kind"][v][0] != "wheel")
        sh = 1 + H["R"] * H["idx"][b]
        assert [v - sh for v in reg] == sorted(pl["region"])
        assert sorted({H["kind"][v][2] for v in blk if H["kind"][v][0] == "wheel"}) == pl["pos"]
    return pools


def random_pools(hh, S, P, T, k, seed):
    rng = Random(f"density4_cq:{hh}:{S}:{P}:{T}:{k}:{seed}")
    used, tused = set(), set()
    return [wr.make_pool_fixed(rng, T, hh, P, S, used, tused) for _ in range(k)]


def part1():
    print("== Part 1: c_q <= 2 (Theorem 1) on every wheel-region pair; formula == direct count")
    stats = dict(max=0, pairs=0)
    for (L, k, P) in WRIN_ROWS:
        scan(f"WRIN host L={L} k={k} P={P} seed=1", wrin_pools(L, k, P, 1), stats)
    for k in range(2, 17):
        pools, T = wr.layout_greedy(6, "ordinary", k, 3, 9216, 1)
        scan(f"greedy L=6 k={k} P=9216 seed=1", pools, stats)
    for seed in (2, 3, 4):
        pools, T = wr.layout_greedy(6, "ordinary", 8, 3, 9216, seed)
        scan(f"greedy L=6 k=8 P=9216 seed={seed}", pools, stats)
        scan(f"WRIN host L=6 k=4 P=9216 seed={seed}", wrin_pools(6, 4, 9216, seed), stats)
    for hh in (1, 2, 4, 6):
        for S in (12, 31, 60):
            scan(f"random h={hh} S={S} P=512 T=40 k=2", random_pools(hh, S, 512, 40, 2, 1), stats)
    for (L, k, P) in ((6, 1, 576), (8, 1, 2048), (10, 1, 3200)):
        scan(f"h=0 host L={L} k={k} P={P} seed=1", wrin_pools(L, k, P, 1, hh=0), stats)
    for S in (12, 31, 60):
        scan(f"random h=0 S={S} P=512 T=40 k=2", random_pools(0, S, 512, 40, 2, 1), stats)
    print(f"  total {stats['pairs']} pairs; largest c_q at any q (in range or not) {stats['max']}")
    assert stats["max"] <= 2


def part2():
    print("== Part 2: WRIN Part 3's union-bound P/T with c = 2 (Theorem 1) next to c = 12 (h = 3, n_R = 80)")
    for L in (6, 8, 10, 16, 32, 64):
        T = L * L
        for k in (1, 8):
            row = []
            for name, theta in (("T-2", T - 2), ("T/2", T // 2)):
                P12 = least_P(T, 3, k, theta, 12)
                P2 = least_P(T, 3, k, theta, 2)
                row.append(f"theta={name}: c=12 P/T={P12 / T:.2f}, c=2 P/T={P2 / T:.2f}")
            print(f"  L={L} T={T} k={k}: " + "; ".join(row))
    print("  least T with every P >= w admissible (real theta = T/2, P = w worst, mu_bar = 2(n_R-1));")
    print("  search starts at T = 5 (w >= 2): T = 4 gives w = 1, a one-site pool with Y = 0 for every P, excluded")
    nR = 80

    def ok_at(T, k, cmax):
        w, theta = T - 3, T / 2
        N = 6 * k * w * nR
        mub = 2 * (nR - 1)
        return theta >= mub and (theta / cmax) * math.log(theta / (math.e * mub)) >= math.log(2 * N)

    for k in (1, 8, 2 ** 20, 2 ** 40):
        out = []
        for cmax in (12, 2):
            T = 5
            while not ok_at(T, k, cmax):
                T += 1
            assert least_P(T - 1, 3, k, (T - 1) / 2, cmax) > T - 4
            assert all(ok_at(U, k, cmax) and least_P(U, 3, k, U / 2, cmax) == U - 3
                       for U in range(T, T + 5000))
            out.append(f"c={cmax}: T>={T}")
        print(f"    k={k}: " + ", ".join(out))


def main():
    t0 = time.time()
    part1()
    part2()
    print(f"total time {time.time() - t0:.0f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
