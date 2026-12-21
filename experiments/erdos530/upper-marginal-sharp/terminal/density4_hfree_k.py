"""max H_j(delta) in layout B for k = 48..128 (Erdős #530, BOUND part P6ε; DENSITY4_HFREE_K.md).

Imports density4_hfree unchanged: layout(rulers, "B") (sigma_j = j-th prime > 2S), direct()
(independent per-delta decomposition) and the rulers of density4_rulers.greedy.

For every pool j, every e in E_j and every Delta in [lo, P-1] (lo = 0 if e > 0, the
same-position class, else 1), H_j(sigma_j*Delta + e) is computed with numpy: for each other pool
j' and residue r in E_j', the Delta solving sigma_j*Delta + e = r (mod sigma_j') form one class
mod sigma_j' (distinct primes), and H[class] += m_j'(r). Only Delta >= 1 entries get load: for
Delta >= 1, delta > S >= |r| so Delta' >= 1 automatically; for Delta = 0 (e > 0), Delta' = 0
(Prop. 1 of DENSITY4_HFREE: no load). The script asserts this against direct() on SPOT seeded
random entries per row and on every row's argmax.

Per row: max H, mean H, m-weighted histogram tail #_w(H >= t) (weight m_j(e)), max h6, the
argmax (j, e, Delta, delta) and its pool set {(j', e', m)} with m >= 1.
Run: python3 -IB density4_hfree_k.py > density4_hfree_k.log   (times and RSS to stderr)
"""
from collections import Counter
from pathlib import Path
import random
import resource
import sys
import time
import numpy as np
if not __debug__: raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from density4_rulers import greedy, check  # noqa: E402
from density4_hfree import layout, direct, TS  # noqa: E402

KS = [48, 64, 96, 128]
PS = [4608, 9216, 65536, 204800]
TPOW = [2, 3]
KT = [8, 16, 24, 32, 48, 64]  # k for the P = sigma_min^t rows
PMAX = 31_000_000        # rows with P above this are listed as not run (time / RSS stop line)
SPOT = 200
KBAND = [8, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]


def band(pools):
    """Delta = 1 entries only (adjacent positions; realizable at every P >= 2):
    H_j(sigma_j + e) = sum_{j' != j} m_j'(sigma_j + e - sigma_j'), since 0 < sigma_j + e < 2 sigma_j' - S
    forces Delta' = 1 and e' = sigma_j + e - sigma_j' (m = 0 when |e'| > S_j').
    Returns (max H, argmax (j, e, delta), number of (j, e) attaining it, max h6 on the band)."""
    best, arg, nbest, h6m = -1, None, 0, 0
    for j, p in enumerate(pools):
        for e in p["E"]:
            d = p["sig"] + e
            H = h6 = 0
            for jj, q in enumerate(pools):
                if jj != j:
                    m = q["E"].get(d - q["sig"], 0)
                    H += m
                    h6 += m == 6
            assert direct(pools, j, d)[::2] == (H, h6)
            h6m = max(h6m, h6)
            if H > best:
                best, arg, nbest = H, (j, e, d), 1
            elif H == best:
                nbest += 1
    return best, arg, nbest, h6m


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
    hist = Counter()      # H -> number of (j, e, Delta)
    whist = Counter()     # H -> sum of m_j(e)
    h6max, best = 0, (-1, None)
    spots = []
    for j, pj in enumerate(pools):
        sj = pj["sig"]
        for e, w in pj["E"].items():
            lo = 0 if e > 0 else 1
            H = np.zeros(P, dtype=np.int16)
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
                    if m == 6:
                        H6[d0::sq] += 1
            Hs = H[lo:]
            bc = np.bincount(Hs)
            for v in np.nonzero(bc)[0]:
                hist[int(v)] += int(bc[v])
                whist[int(v)] += w * int(bc[v])
            h6max = max(h6max, int(H6.max()))
            mx = int(Hs.max())
            if mx > best[0]:
                Dl = int(np.argmax(Hs)) + lo
                best = (mx, (j, e, Dl, sj * Dl + e))
            for _ in range(SPOT // (k * 31) + (rng.random() < (SPOT % (k * 31)) / (k * 31))):
                Dl = rng.randrange(lo, P)
                h, c, h6 = direct(pools, j, sj * Dl + e)
                assert (h, h6) == (int(H[Dl]), int(H6[Dl])), (j, e, Dl)
                spots.append(1)
    j, e, Dl, delta = best[1]
    assert direct(pools, j, delta)[0] == best[0]
    n = sum(hist.values())
    assert n == k * (31 * (P - 1) + 15)
    mean = sum(v * c for v, c in hist.items()) / n
    wmean = sum(v * c for v, c in whist.items()) / sum(whist.values())
    return dict(n=n, max=best[0], arg=best[1], mean=mean, wmean=wmean, h6max=h6max,
                wge=[sum(c for v, c in whist.items() if v >= t) for t in TS],
                top=sorted(hist.items())[-4:], spots=len(spots),
                pset=pool_set(pools, j, delta))


def main():
    T0 = time.time()
    rng = random.Random("density4_hfree_k")
    allr = list(greedy(max(KS)))
    check(allr)
    print("# layout B (density4_hfree.layout), H_j(delta) over every realizable (j, e, Delta)")
    print(f"# t list for #_w(H>=t) (weight m_j(e)): {TS}; SPOT={SPOT} random entries + argmax per row"
          " re-checked by density4_hfree.direct")
    rows = []
    for k in KS:
        rows += [(k, P, "") for P in PS]
    for t in TPOW:
        for k in KT:
            smin = min(layout(allr[:k], "B")[i]["sig"] for i in range(k))
            rows.append((k, smin ** t, f"sigma_min^{t}"))
    for k, P, tag in rows:
        pools = layout(allr[:k], "B")
        smin, smax = min(p["sig"] for p in pools), max(p["sig"] for p in pools)
        head = f"k={k:3d} P={P:9d}{' (' + tag + ')' if tag else ''} S={max(p['S'] for p in pools)} sig=[{smin},{smax}]"
        if P > PMAX:
            print(head + f" NOT RUN (P > {PMAX})", flush=True)
            continue
        t0 = time.time()
        r = run_row(pools, P, rng)
        j, e, Dl, delta = r["arg"]
        print(head + f" n={r['n']} maxH={r['max']} (pool {j + 1}, e={e}, Delta={Dl}, delta={delta})"
              f" maxh6={r['h6max']} meanH={r['mean']:.4f} meanH_w={r['wmean']:.4f}\n"
              f"    argmax pool set (j', e', m): {r['pset']}\n"
              f"    top of histogram (H, count): {r['top']}\n"
              f"    #_w(H>=t) t={TS}: {r['wge']}  (total weight {36 * k * (P - 1) + 15 * k})", flush=True)
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6
        sys.stderr.write(f"k={k} P={P} {time.time() - t0:.1f}s spots={r['spots']} maxRSS={rss:.2f}GB\n")
    print("# Delta = 1 band (P-free lower bound on max H at every P >= 2): k, maxH, argmax, #attaining, max h6")
    allr = list(greedy(max(KBAND)))
    check(allr)
    for k in KBAND:
        t0 = time.time()
        pools = layout(allr[:k], "B")
        b, (j, e, d), nb, h6m = band(pools)
        print(f"band k={k:3d} S={max(p['S'] for p in pools)} maxH={b} (pool {j + 1}, e={e}, delta={d}) "
              f"attained by {nb} (j,e) maxh6={h6m} pool set {pool_set(pools, j, d)}", flush=True)
        sys.stderr.write(f"band k={k} {time.time() - t0:.1f}s\n")
    sys.stderr.write(f"total {time.time() - T0:.1f}s\n")


if __name__ == "__main__":
    main()
