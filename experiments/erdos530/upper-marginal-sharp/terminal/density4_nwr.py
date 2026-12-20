"""N(delta) and worst-case wheel-region load over every realizable wheel delta, as k grows
(Erdős #530, BOUND part P6v; see DENSITY4_NWR.md).

Layout: density4_wr.layout_greedy(6, "ordinary", k, 3, 9216) (imported unchanged), k = 2, 4, 8, 16, 32.
For every pool j and every realizable delta = slot_j*Dl + e (0 <= Dl < P, e in {0} u +-diff(D_j),
delta >= 1; DENSITY4_WR section 3's set) the script computes
  N(delta)   = #{j' != j : pool j' has a region pair at difference delta that is not s-family}
               (s-family = both sites in the same record and on the same side; DENSITY4_WR Lemma B2),
  worst wr   = sum_{j' != j} (sum of the w largest c_{j'}(delta, p) over p in 0..P-1)  (Lemma A1's c),
  drawn wr   = sum_{j' != j} sum_{p in pos_{j'}} c_{j'}(delta, p),
and reports the max of each per pool and per k, with the delta attaining it.

Cross-checks (assertions): for every pool, the non-s-family pair count at every delta equals
rr - (Lemma B1's s-family part), with rr from density4_wr.diff_counter; drawn wr equals the
direct region-wheel pair count diff_counter(region, wheel) at every realizable delta; for k <= 4,
c_{j'}(delta, .) is recounted over Reg x D at every realizable delta with C > 0 and at 2000 seeded
realizable deltas.

Run: python3 -IB density4_nwr.py > density4_nwr.log   (assertions must be on; times go to stderr)
"""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from pathlib import Path
from random import Random
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_wr as wr
from density4_random import diffs

LEVEL, TABLE, HH, P = 6, "ordinary", 3, 9216
KS = [2, 4, 8, 16, 32]
SAMPLE = 2000


def realizable(pl):
    """Sorted realizable deltas of pool pl (DENSITY4_WR section 3)."""
    es = sorted({0} | {s * d for d in diffs(pl["D"]) for s in (1, -1)})
    out = set()
    for e in es:
        for Dl in range(P):
            d = pl["slot"] * Dl + e
            if d >= 1:
                out.add(d)
    return sorted(out)


def nons_counter(pl):
    """Counter delta -> number of non-s-family region pairs of pl at difference delta (direct)."""
    half = pl["hh"] + 1
    reg = pl["region"]
    lab = [(i // (2 * half), (i % (2 * half)) >= half) for i in range(len(reg))]
    c = Counter()
    for a in range(len(reg)):
        for b in range(a + 1, len(reg)):
            if lab[a] != lab[b]:
                c[abs(reg[a] - reg[b])] += 1
    return c


def sfam(pl, delta):
    """Lemma B1's s-family part: 20 if delta is s*b with b in (B-B)_{>0} and delta <= bw, else 0."""
    B, s = pl["B"], pl["step"]
    if delta <= pl["bw"] and delta % s == 0 and delta // s in {x - y for x in B for y in B if x > y}:
        return 20
    return 0


def vres(pl):
    """residue mod slot -> list of v = d - r (with multiplicity), so c(delta, p) counts v with
    delta = omega + slot*p + v."""
    out = defaultdict(list)
    for r in pl["region"]:
        for x in pl["D"]:
            v = x - r
            out[v % pl["slot"]].append(v)
    return out


def c_of(pl, vr, delta):
    """Counter p -> c(delta, p) for 0 <= p < P (Lemma A1)."""
    cp = Counter()
    base = delta - pl["omega"]
    for v in vr.get(base % pl["slot"], ()):
        p = (base - v) // pl["slot"]
        if 0 <= p < P:
            cp[p] += 1
    return cp


def c_brute(pl, delta):
    cp = Counter()
    for r in pl["region"]:
        for x in pl["D"]:
            q, m = divmod(delta + r - x - pl["omega"], pl["slot"])
            if m == 0 and 0 <= q < P:
                cp[q] += 1
    return cp


def run(k):
    t0 = time.time()
    pools, T = wr.layout_greedy(LEVEL, TABLE, k, HH, P)
    w = pools[0]["w"]
    print(f"greedy L={LEVEL} {TABLE} k={k}: T={T} h={HH} w={w} P={P} S={[pl['S'] for pl in pools]}", flush=True)
    nons = [nons_counter(pl) for pl in pools]
    for pl, ns in zip(pools, nons):           # cross-check N's pair classes against rr - s-family
        rrc = wr.diff_counter(pl["region"])
        for d in set(rrc) | set(ns):
            assert ns.get(d, 0) == rrc.get(d, 0) - sfam(pl, d), (d, ns.get(d, 0), rrc.get(d, 0))
    ncount = Counter()                         # delta -> #pools with a non-s-family pair at delta
    for ns in nons:
        ncount.update(ns.keys())
    vrs = [vres(pl) for pl in pools]
    wrd = [wr.diff_counter(pl["region"], pl["wheel"]) for pl in pools]
    posset = [set(pl["pos"]) for pl in pools]
    rng = Random(f"density4_nwr:sample:{k}")
    nbrute = 0
    allN = allW = allD = allP = (0, None, None)
    nreal = 0
    for j, pl in enumerate(pools):
        R = realizable(pl)
        nreal += len(R)
        Rset = set(R)
        # N(delta): only deltas that are some pool's non-s-family difference can be positive
        bestN = (0, None)
        for d, n in ncount.items():
            if d in Rset:
                n -= 1 if d in nons[j] else 0
                if n > bestN[0] or (n == bestN[0] and bestN[1] is not None and d < bestN[1]):
                    bestN = (n, d)
        # wr: only pools j' whose window [omega'-rho', omega'+Wbar'] meets R
        worst = Counter()
        drawn = Counter()
        positive = set()
        for j2, p2 in enumerate(pools):
            if j2 == j:
                continue
            lo = p2["omega"] - p2["rho"]
            hi = p2["omega"] + p2["slot"] * (P - 1) + p2["S"]
            for d in R[bisect_left(R, lo):bisect_right(R, hi)]:
                cp = c_of(p2, vrs[j2], d)
                if not cp:
                    assert wrd[j2].get(d, 0) == 0
                    continue
                assert p2["S"] < pl["S"]       # Lemma A4
                vals = sorted(cp.values(), reverse=True)
                worst[d] += sum(vals[:w])
                dw = sum(c for p, c in cp.items() if p in posset[j2])
                assert dw == wrd[j2].get(d, 0)  # drawn wr = direct region-wheel pair count
                drawn[d] += dw
                positive.add((j2, d))
                if k <= 4:
                    assert cp == c_brute(p2, d)
                    nbrute += 1
            if k <= 4:                         # seeded sample of realizable deltas, any C
                for d in rng.sample(R, min(SAMPLE, len(R))):
                    assert c_of(p2, vrs[j2], d) == c_brute(p2, d)
                    assert wrd[j2].get(d, 0) == sum(c for p, c in c_brute(p2, d).items() if p in posset[j2])
                    nbrute += 1
        npos = Counter(d for _, d in positive)
        mp = max(npos.items(), key=lambda t: (t[1], -t[0]), default=(None, 0))
        bw_ = max(worst.items(), key=lambda t: (t[1], -t[0]), default=(None, 0))
        bd_ = max(drawn.items(), key=lambda t: (t[1], -t[0]), default=(None, 0))
        nlow = sum(1 for p2 in pools if p2["S"] < pl["S"])
        print(f"  pool {j} (S={pl['S']}, {nlow} shorter): |realizable|={len(R)}; max N={bestN[0]} (delta={bestN[1]}); "
              f"max worst-case sum wr={bw_[1]} (delta={bw_[0]}); max drawn sum wr={bd_[1]} (delta={bd_[0]}); "
              f"(j',delta) with C>0: {len(positive)}; most pools with C>0 at one delta={mp[1]} (delta={mp[0]}), "
              f"at the worst-case delta={npos.get(bw_[0], 0)}", flush=True)
        if mp[1] > allP[0]:
            allP = (mp[1], mp[0], j)
        if bestN[0] > allN[0]:
            allN = (bestN[0], bestN[1], j)
        if bw_[1] > allW[0]:
            allW = (bw_[1], bw_[0], j)
        if bd_[1] > allD[0]:
            allD = (bd_[1], bd_[0], j)
    print(f"  k={k}: {nreal} (pool, realizable delta) pairs; max N={allN[0]} (pool {allN[2]}, delta={allN[1]}); "
          f"max worst-case sum wr={allW[0]} (pool {allW[2]}, delta={allW[1]}); "
          f"max drawn sum wr={allD[0]} (pool {allD[2]}, delta={allD[1]}); "
          f"most pools with C>0 at one delta={allP[0]} (pool {allP[2]}, delta={allP[1]}); "
          f"brute-force c checks={nbrute}, 0 failures", flush=True)
    print(f"time k={k} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    t0 = time.time()
    for k in KS:
        run(k)
    print(f"time total {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
