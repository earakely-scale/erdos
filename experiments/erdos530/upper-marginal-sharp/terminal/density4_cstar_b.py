"""Exact c* = max c_j(delta) in the ORIGINAL layout B (Erdős #530, BOUND part P6ρ2; DENSITY4_CSTAR_B.md).

Imports density4_hfree unchanged: layout(rulers, "B") (sigma_j = j-th prime > 2S), direct()
(independent per-delta decomposition) and the rulers of density4_rulers.greedy.

Convention of DENSITY4_HFREE_K: a source difference is delta = sigma_j*Delta + e, e in E_j, with
Delta in [lo, P-1] (lo = 0 if e > 0, else 1); pool j' != j contributes m_j'(r) when
delta = sigma_j'*a + r, a >= 1, r in E_j'. c = number of contributing pools, H = sum of m.
Same numpy loop as density4_hfree_k.run_row, with an extra counter C (+1 per contributing pool:
the residues r of one pool j' give distinct classes mod sigma_j', so C counts pools).

Per row: c* with its argmax (j, e, Delta, delta) and pool set, the top of the c histogram,
max H (asserted equal to density4_hfree_k.log where the row overlaps), max h6.
Run: python3 -IB density4_cstar_b.py > density4_cstar_b.log            (times and RSS to stderr)
     CSTAR_B_BIG=1 python3 -IB density4_cstar_b.py > density4_cstar_b_big.log    (k = 48, 64 at sigma_min^2)
(an environment variable, not an argument: density4_hdist reads sys.argv when imported)
"""
from collections import Counter
from pathlib import Path
import os
import random
import resource
import sys
import time
import numpy as np
if not __debug__: raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from density4_rulers import greedy, check  # noqa: E402
from density4_hfree import layout, direct  # noqa: E402

KT1 = [8, 16, 24, 32, 48, 64, 96, 128]          # P = sigma_min (t = 1)
KT2 = [8, 16, 24, 32]                           # P = sigma_min^2 (t = 2), default run
KT2_BIG = [48, 64]           # the rest of HFREE_K's sigma_min^2 grid: CSTAR_B_BIG=1 mode, own log (~10-25 min each)
KT2_NOT_RUN = [96, 128]                         # P ~ 7e7 .. 1.5e8: 1-2 h each, listed only
KS = [48, 64, 96, 128]                          # HFREE_K's main rows, for the maxH cross-check
PS = [4608]            # HFREE_K also has 9216, 65536, 204800: see DENSITY4_CSTAR_B.md §1 (first run)
SPOT = 200
# max H as logged in density4_hfree_k.log (k, P) -> maxH
HFREE_K_MAXH = {
    (48, 4608): 15, (48, 9216): 15, (48, 65536): 15, (48, 204800): 16,
    (64, 4608): 15, (64, 9216): 15, (64, 65536): 16, (64, 204800): 16,
    (96, 4608): 26, (96, 9216): 26, (96, 65536): 26, (96, 204800): 26,
    (128, 4608): 16, (128, 9216): 16, (128, 65536): 16, (128, 204800): 16,
    (8, 410881): 18, (16, 1957201): 18, (24, 4255969): 20, (32, 7327849): 20,
    (48, 16638241): 21, (64, 30880249): 21,
}


def pool_set(pools, j, delta):
    out = []
    for jj, q in enumerate(pools):
        if jj == j:
            continue
        sq, Sq = q["sig"], q["S"]
        e = delta % sq
        if e > Sq:
            e -= sq
        if abs(e) > Sq or (delta - e) // sq < 1:
            continue
        m = 6 if e == 0 else (1 if abs(e) in q["diff"] else 0)
        if m:
            out.append((jj + 1, e, m))
    return out


def run_row(pools, P, rng):
    k = len(pools)
    chist = Counter()
    h6max = 0
    bestH, bestC = (-1, None), (-1, None)
    nspot = 0
    for j, pj in enumerate(pools):
        sj = pj["sig"]
        for e in pj["E"]:
            lo = 0 if e > 0 else 1
            H = np.zeros(P, dtype=np.int16)
            C = np.zeros(P, dtype=np.int8)
            H6 = np.zeros(P, dtype=np.int8)
            for jj, q in enumerate(pools):
                if jj == j:
                    continue
                sq = q["sig"]
                inv = pow(sj, -1, sq)
                for r, m in q["E"].items():
                    d0 = (r - e) * inv % sq
                    if d0 == 0:
                        d0 = sq              # Delta >= 1 only
                    H[d0::sq] += m
                    C[d0::sq] += 1
                    if m == 6:
                        H6[d0::sq] += 1
            Cs, Hs = C[lo:], H[lo:]
            bc = np.bincount(Cs)
            for v in np.nonzero(bc)[0]:
                chist[int(v)] += int(bc[v])
            h6max = max(h6max, int(H6.max()))
            mh = int(Hs.max())
            if mh > bestH[0]:
                Dl = int(np.argmax(Hs)) + lo
                bestH = (mh, (j, e, Dl, sj * Dl + e))
            mc = int(Cs.max())
            if mc > bestC[0]:
                Dl = int(np.argmax(Cs)) + lo
                bestC = (mc, (j, e, Dl, sj * Dl + e))
            for _ in range(SPOT // (k * 31) + (rng.random() < (SPOT % (k * 31)) / (k * 31))):
                Dl = rng.randrange(lo, P)
                h, c, h6 = direct(pools, j, sj * Dl + e)
                assert (h, c, h6) == (int(H[Dl]), int(C[Dl]), int(H6[Dl])), (j, e, Dl)
                nspot += 1
    for best, idx in ((bestH, 0), (bestC, 1)):
        j, e, Dl, delta = best[1]
        assert direct(pools, j, delta)[idx] == best[0]
    n = sum(chist.values())
    assert n == k * (31 * (P - 1) + 15)
    j, e, Dl, delta = bestC[1]
    return dict(n=n, maxH=bestH[0], argH=bestH[1], cstar=bestC[0], argC=bestC[1], h6max=h6max,
                ctop=sorted(chist.items())[-4:], spots=nspot, pset=pool_set(pools, j, delta))


def main():
    T0 = time.time()
    big = os.environ.get("CSTAR_B_BIG") == "1"
    rng = random.Random("density4_cstar_b" + ("_big" if big else ""))
    allr = list(greedy(128))
    check(allr)
    print("# layout B (density4_hfree.layout): c* = max c_j(delta) over every realizable (j, e, Delta)")
    print(f"# SPOT={SPOT} random entries + both argmaxes per row re-checked by density4_hfree.direct;"
          " maxH asserted equal to density4_hfree_k.log on overlapping rows")
    rows = []
    if big:
        rows = [(k, "sigma_min^2") for k in KT2_BIG]
    else:
        for k in KT1:
            rows.append((k, "sigma_min^1"))
        for k in KS:
            rows += [(k, P) for P in PS]
        for k in KT2 + KT2_NOT_RUN:
            rows.append((k, "sigma_min^2"))
    for k, P in rows:
        pools = layout(allr[:k], "B")
        smin, smax = min(p["sig"] for p in pools), max(p["sig"] for p in pools)
        tag = ""
        if isinstance(P, str):
            tag, P = P, smin ** int(P[-1])
        head = (f"k={k:3d} P={P:10d}{' (' + tag + ')' if tag else ''} S={max(p['S'] for p in pools)}"
                f" sig=[{smin},{smax}]")
        if tag == "sigma_min^2" and k in KT2_NOT_RUN:
            print(head + " NOT RUN (cost 1-2 h)", flush=True)
            continue
        t0 = time.time()
        r = run_row(pools, P, rng)
        if (k, P) in HFREE_K_MAXH:
            assert r["maxH"] == HFREE_K_MAXH[(k, P)], (k, P, r["maxH"])
        j, e, Dl, delta = r["argC"]
        print(head + f" c*={r['cstar']} (pool {j + 1}, e={e}, Delta={Dl}, delta={delta})"
              f" maxH={r['maxH']}{' =HFREE_K' if (k, P) in HFREE_K_MAXH else ''} maxh6={r['h6max']}\n"
              f"    c* pool set (j', e', m): {r['pset']}\n"
              f"    top of c histogram (c, count): {r['ctop']}", flush=True)
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6
        sys.stderr.write(f"k={k} P={P} {time.time() - t0:.1f}s spots={r['spots']} maxRSS={rss:.2f}GB\n")
    sys.stderr.write(f"total {time.time() - T0:.1f}s\n")


if __name__ == "__main__":
    main()
