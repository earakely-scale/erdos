#!/usr/bin/env python3
"""DENSITY4_GAP0 (Erdős #530, BOUND part P6j): the Δ = 0 cross-pool event.

A wheel pair of pool j at positions p < p' = p + g with labels d, d' has difference
delta = sigma_j g + (d' - d).  If delta is a difference of ruler D_{j'} (j' != j), pool j'
adds exactly w four-sets to that pair at once (DENSITY4_PROOF, "The Δ = 0 case").
For fixed rulers the event "pool j' does this to some wheel pair of pool j" is exactly
    pos_j contains two positions at distance g, for some g in B_{j,j'},
    B_{j,j'} = {g >= 1 : (sigma_j g + (D_j - D_j)) meets diff(D_{j'})}  subset of [1, G_{j,j'}],
    G_{j,j'} = floor((S_j + S_{j'}) / sigma_j)   (0 when S_{j'} <= S_j).

(a) Brute force, every w-subset X of {0..P-1}, P <= 20, every G <= 4:
    #{X : all consecutive gaps > G} == C(P - (w-1)G, w)                [Lemma 1]
    Pr[X has a pair at distance in B] <= |B| w(w-1)/P, every B in [1,4] [Lemma 2]
    Pr[min gap <= G] <= G w(w-1)/P                                       [Lemma 2, B = [1,G]]
(b) Every logged row of density4_random.log: rebuild the chosen layout with
    density4_random.make_host (no edits to it), assert the logged labels, list S_j, G_{j,j'},
    |B_j|, the step-2 bounds, the least P at which they are <= 1/4, and count the event in
    the seeded layout (layout seed 1, as logged) and in seeds 2..5 at the same (hh, P).
stdlib only; run with assertions on:  python3 -IB density4_gap0.py > density4_gap0.log
"""
import math
import re
import resource
import sys
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_random as d4r  # noqa: E402  (sets up its own sibling paths)

PMAX, GMAX = 20, 4


def C(n, r):
    return math.comb(n, r) if 0 <= r <= n else 0


def brute():
    """Lemma 1 and Lemma 2 for every P <= PMAX by enumerating all subsets as bitmasks."""
    checks = fails = 0
    worst = Fraction(0)
    for P in range(1, PMAX + 1):
        # tally[w][gm]: number of w-subsets whose set of pair distances <= GMAX is gm (bitmask)
        tally = [dict() for _ in range(P + 1)]
        for X in range(1 << P):
            gm = 0
            for g in range(1, GMAX + 1):
                if X & (X >> g):
                    gm |= 1 << g
            w = bin(X).count("1")
            t = tally[w]
            t[gm] = t.get(gm, 0) + 1
        for w in range(1, P + 1):
            tot = C(P, w)
            assert sum(tally[w].values()) == tot
            for G in range(0, GMAX + 1):
                low = (1 << (G + 1)) - 2          # bits 1..G
                cnt = sum(c for gm, c in tally[w].items() if not gm & low)
                checks += 1
                if cnt != C(P - (w - 1) * G, w):
                    fails += 1
                    print(f"  LEMMA1 FAIL P={P} w={w} G={G}: {cnt} != {C(P - (w - 1) * G, w)}")
            for B in range(2, 1 << (GMAX + 1), 2):  # nonempty subsets of {1..GMAX}
                hit = sum(c for gm, c in tally[w].items() if gm & B)
                bound = Fraction(bin(B).count("1") * w * (w - 1), P)
                checks += 1
                if Fraction(hit, tot) > bound:
                    fails += 1
                    print(f"  LEMMA2 FAIL P={P} w={w} B={B:b}")
                if bound:
                    worst = max(worst, Fraction(hit, tot) / bound)
    return checks, fails, worst


def gap0_sets(labels):
    """Per pool j: S_j, sigma_j, {j': G_{j,j'}} and B_j = union of B_{j,j'}."""
    k = len(labels)
    S = [D[-1] for D in labels]
    dif = [{b - a for a, b in combinations(D, 2)} for D in labels]
    out = []
    for j in range(k):
        sig = 2 * S[j] + 1
        E = sorted({b - a for a in labels[j] for b in labels[j]})   # 31 values in [-S_j, S_j]
        assert len(E) == 31 and min(E) == -S[j]
        Gs, Bj, Bjj = {}, set(), {}
        for jp in range(k):
            if jp == j:
                continue
            G = (S[j] + S[jp]) // sig
            assert (G == 0) == (S[jp] <= S[j])
            B = {g for g in range(1, G + 1) if any(sig * g + e in dif[jp] for e in E)}
            assert all(sig * g + e not in dif[jp] for g in range(G + 1, G + 4) for e in E)
            Gs[jp], Bjj[jp] = G, B
            Bj |= B
        out.append(dict(S=S[j], sig=sig, G=Gs, B=Bjj, Bj=Bj, Gj=max(Gs.values(), default=0)))
    return out


def events(labels, pos, info):
    """Exact count, in a concrete layout, of (j, j', wheel pair) with a Δ = 0 contribution."""
    dif = [{b - a for a, b in combinations(D, 2)} for D in labels]
    n_pairs = n_pos = 0
    for j, I in enumerate(info):
        P_ = set(pos[j])
        for g in sorted(I["Bj"]):
            for p in pos[j]:
                if p + g in P_:
                    n_pos += 1
                    for d in labels[j]:
                        for dd in labels[j]:
                            delta = I["sig"] * g + dd - d
                            n_pairs += sum(1 for jp in I["B"] if delta in dif[jp])
    return n_pos, n_pairs


def p_union_minGap(P, w, Gj):
    """Exact Pr[some pool j has min gap <= G_j], pools independent (model)."""
    keep = Fraction(1)
    for G in Gj:
        keep *= Fraction(C(P - (w - 1) * G, w), C(P, w))
    return 1 - keep


def least_P(f, lo):
    """Least P >= lo with f(P) <= 1/4 (f nonincreasing in P)."""
    hi = max(lo, 2)
    while f(hi) > Fraction(1, 4):
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if f(mid) <= Fraction(1, 4):
            hi = mid
        else:
            lo = mid + 1
    return lo


def rows_from_log(path):
    rows, cur = [], None
    for line in open(path):
        m = re.match(r"random L=(\d+) table=(\w+) k=(\d+) layout_seed=(\d+)", line)
        if m:
            cur = dict(L=int(m[1]), table=m[2], k=int(m[3]), seed=int(m[4]))
            rows.append(cur)
            continue
        m = re.search(r"chosen: T=(\d+) V=\d+ helpers/record=(\d+) w=(\d+) P=(\d+) S=(\d+)", line)
        if m:
            cur.update(T=int(m[1]), hh=int(m[2]), w=int(m[3]), P=int(m[4]), Smax=int(m[5]))
        m = re.search(r"labels=(\[\[.*\]\])", line)
        if m:
            cur["labels"] = eval(m[1], {"__builtins__": {}})
        m = re.search(r"wheel_two_positions=(\d+)", line)
        if m:
            cur["two"] = int(m[1])
    return rows


def pool_positions(H):
    pos = [set() for _ in range(H["k"])]
    for x, kd in H["kind"].items():
        if kd[0] == "wheel":
            pos[kd[1]].add(kd[2])
    return [sorted(p) for p in pos]


def main():
    t0 = time.time()
    print("DENSITY4_GAP0: the Δ = 0 cross-pool event (P6j)")
    print(f"(a) brute force, P <= {PMAX}, all w, G <= {GMAX}, all B in [1,{GMAX}]")
    checks, fails, worst = brute()
    print(f"  checks={checks} failures={fails}; max Pr/bound over B = {worst} = {float(worst):.4f}")
    assert fails == 0
    print("(b) logged rows of density4_random.log")
    for r in rows_from_log(HERE / "density4_random.log"):
        L, k, T, w, P = r["L"], r["k"], r["T"], r["w"], r["P"]
        H = d4r.make_host(L, r["table"], k, r["hh"], P, r["seed"])
        assert H["labels"] == r["labels"], "rebuilt labels differ from the log"
        assert H["S"] == r["Smax"] and H["w"] == w
        info = gap0_sets(r["labels"])
        pos = pool_positions(H)
        assert all(len(p) == w for p in pos)
        print(f"L={L} k={k} T={T} w={w} P={P} P/T={P // T}  S_j={[I['S'] for I in info]}")
        for j, I in enumerate(info):
            if I["Gj"]:
                gl = " ".join(f"{jp}:{G}" for jp, G in I["G"].items() if G)
                print(f"  pool {j}: S={I['S']} sigma={I['sig']} G_(j,j')[{gl}] "
                      f"B_j={sorted(I['Bj'])} |B_j|={len(I['Bj'])}")
        sumG = sum(I["Gj"] for I in info)
        sumB = sum(len(I["Bj"]) for I in info)
        ww = w * (w - 1)
        mean = sum(Fraction((P - g) * ww, P * (P - 1)) for I in info for g in I["Bj"])
        u1 = Fraction(sumB * ww, P)
        u2 = p_union_minGap(P, w, [I["Gj"] for I in info])
        Hk = sum(Fraction(1, i) for i in range(1, k + 1))
        u3 = Fraction(ww, P) * (Fraction(k, 2) + Fraction(H["S"], 30) * Hk)  # Theorem 2 form
        assert mean <= u1 <= u3
        assert sumB <= sumG <= Fraction(k, 2) + Fraction(H["S"], 30) * Hk
        # when every B_j is an initial segment {1..b_j}, the event in pool j IS "min gap <= b_j"
        seg = all(I["Bj"] == set(range(1, len(I["Bj"]) + 1)) for I in info)
        bs = [len(I["Bj"]) for I in info]
        ex = p_union_minGap(P, w, bs) if seg else None
        assert not seg or ex <= u2
        exs = f"{float(ex):.4f}" if seg else "n/a (some B_j not an initial segment)"
        print(f"  sum_j G_j={sumG} sum_j |B_j|={sumB}  E[#gap events]={float(mean):.4f}  "
              f"bound |B|w(w-1)/P={float(u1):.4f}  Pr[some min gap <= G_j]={float(u2):.4f}  "
              f"Thm2 bound={float(u3):.4f}  B_j initial segments={seg}  exact Pr[event]={exs}")
        if sumB:
            P1 = -(-4 * sumB * ww // 1)
            P2 = least_P(lambda Q: p_union_minGap(Q, w, [I["Gj"] for I in info]), w)
            P3 = math.ceil(4 * ww * (Fraction(k, 2) + Fraction(H["S"], 30) * Hk))
            assert seg, "every logged row has initial-segment B_j"
            P4 = least_P(lambda Q: p_union_minGap(Q, w, bs), w)
            print(f"  least P with Pr <= 1/4: exact {P4} (P/T={P4 / T:.0f}), "
                  f"|B|-bound {P1} (P/T={P1 / T:.0f}), "
                  f"min-gap G_j {P2} (P/T={P2 / T:.0f}), Thm2 {P3} (P/T={P3 / T:.0f})")
        n_pos, n_pairs = events(r["labels"], pos, info)
        # an event puts load >= w on a two-position wheel pair; logged max is below w => none
        assert n_pos == 0 or r["two"] >= w
        print(f"  seeded layout (seed {r['seed']}): gap events={n_pos} affected (pair, j')={n_pairs}"
              f"  [logged max two-position load {r['two']} vs w={w}]")
        if k >= 2:
            cnts = []
            for sd in range(2, 6):
                H2 = d4r.make_host(L, r["table"], k, r["hh"], P, sd)
                info2 = gap0_sets(H2["labels"])
                cnts.append(events(H2["labels"], pool_positions(H2), info2)[0])
            print(f"  same (hh,P), layout seeds 2-5 (not searched or load-tested): gap events={cnts}")
    ru = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.1f}s maxrss {ru // 1024} MB", file=sys.stderr)


if __name__ == "__main__":
    main()
