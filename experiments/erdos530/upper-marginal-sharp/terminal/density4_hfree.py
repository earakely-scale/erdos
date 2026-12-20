"""H_j(delta) under two slot layouts (Erdős #530, BOUND part P6l; DENSITY4_HFREE.md).

Rulers: Lemma 1's greedy (density4_rulers.greedy, imported unchanged), k = 2..KMAX.
Layout A (current): slot sigma_j = 2 S_j + 1, S_j = max D_j.
Layout B (proposed): S = max_j S_j, sigma_j = the j-th prime > 2S (distinct primes).

For pool j, a realizable wheel-pair difference is delta = sigma_j*Delta + e with e in
E_j = {0} u +-diff(D_j), 1 <= Delta <= P-1, or Delta = 0 and e > 0 (same position).
For j' != j write delta = sigma_j'*Delta' + e' with |e'| <= S_j' (unique, sigma_j' >= 2S_j'+1);
m_j'(0) = 6, m_j'(e') = 1 if |e'| in diff(D_j'), else 0;
H_j(delta) = sum over j' != j with Delta' >= 1 of m_j'(e')   (DENSITY4_PROOF Part 2),
c_j(delta) = number of such j' with m_j' >= 1,  h6 = number with e' = 0.
gap0 = number of (delta, j') with Delta' = 0 and delta in diff(D_j') (DENSITY4_GAP0's event).

H is computed by enumerating, for every (j, e, j', r in E_j'), the progression of Delta that
solves sigma_j*Delta + e = r (mod sigma_j'); every realizable (Delta, e) is then a list entry.
A direct per-delta decomposition (independent code) re-checks SPOT random entries per row.
Deterministic; times to stderr. Run: python3 -IB density4_hfree.py > density4_hfree.log
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import math
import random
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
from density4_rulers import greedy, check  # noqa: E402
from density4_hdist import log_b  # noqa: E402  (min(1, Markov, optimised MGF) per (h1, h6))

KS = [2, 3, 4, 6, 8, 12, 16, 24, 32]
PS = [4608, 9216, 65536, 204800]   # DENSITY4_RANDOM logged P range (4608..204800)
BIG = []
SPOT = 200
TS = [1, 2, 3, 4, 6, 7, 8, 12]
TT = [36, 64, 100]                  # T = L^2 at L = 6, 8, 10; w = T - 3, theta = T/2


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def primes_above(x, k):
    out, n = [], x + 1
    while len(out) < k:
        if is_prime(n):
            out.append(n)
        n += 1
    return out


def diffs(D):
    return sorted(abs(a - b) for a, b in combinations(D, 2))


def layout(rulers, kind):
    k = len(rulers)
    if kind == "A":
        sig = [2 * D[-1] + 1 for D in rulers]
    else:
        S = max(D[-1] for D in rulers)
        sig = primes_above(2 * S, k)
        assert all(s > 2 * S for s in sig) and len(set(sig)) == k
    pools = []
    for D, s in zip(rulers, sig):
        assert s >= 2 * D[-1] + 1          # unique decomposition with |e| <= S_j
        ds = diffs(D)
        E = {0: 6}
        for d in ds:
            E[d] = 1
            E[-d] = 1
        pools.append(dict(D=D, S=D[-1], sig=s, E=E, diff=set(ds)))
    return pools


def pool_H(pools, j, P):
    """For each e in E_j: lists H[Delta], C[Delta], H6[Delta]; and the gap0 count."""
    pj = pools[j]
    sj = pj["sig"]
    out, gap0 = {}, 0
    for e in pj["E"]:
        H = [0] * P
        C = [0] * P
        H6 = [0] * P
        for jj, q in enumerate(pools):
            if jj == j:
                continue
            sq, Sq = q["sig"], q["S"]
            g = math.gcd(sj, sq)
            mod = sq // g
            inv = pow(sj // g, -1, mod) if mod > 1 else 0
            for r, m in q["E"].items():
                c = (r - e) % sq
                if c % g:
                    continue
                d0 = (c // g) * inv % mod
                for Dl in range(d0, P, mod):
                    delta = sj * Dl + e
                    if delta <= 0:
                        continue
                    if delta >= sq + r:      # Delta' >= 1
                        H[Dl] += m
                        C[Dl] += 1
                        if r == 0:
                            H6[Dl] += 1
                    elif delta == r:         # Delta' = 0, delta in diff(D_j')
                        gap0 += 1
        out[e] = (H, C, H6)
    return out, gap0


def direct(pools, j, delta):
    """Independent per-delta decomposition."""
    H = c = h6 = 0
    for jj, q in enumerate(pools):
        if jj == j:
            continue
        sq, Sq = q["sig"], q["S"]
        e = delta % sq
        if e > Sq:
            e -= sq
        assert (delta - e) % sq == 0
        if abs(e) > Sq:              # only possible in layout B: no ww pair of pool j'
            continue
        Dl = (delta - e) // sq
        if Dl < 1:
            continue
        m = 6 if e == 0 else (1 if abs(e) in q["diff"] else 0)
        H += m
        c += m > 0
        h6 += e == 0
    return H, c, h6


def run_row(rulers, kind, P, rng):
    pools = layout(rulers, kind)
    k = len(pools)
    hist, chist, h6hist = Counter(), Counter(), Counter()
    whist = Counter()          # weighted by m_j(e): wheel pairs per position pair
    W1 = Counter()             # (h1, h6) -> sum of m_j(e) over (Delta >= 1, e)
    W0 = Counter()             # (h1, h6) -> number of (Delta = 0, e > 0): w pairs each
    best = (-1, None)
    gap0 = 0
    nvals = 0
    spots = []
    for j in range(k):
        res, g0 = pool_H(pools, j, P)
        gap0 += g0
        for e, (H, C, H6) in res.items():
            lo = 0 if e > 0 else 1
            Hs, Cs, H6s = H[lo:], C[lo:], H6[lo:]
            nvals += len(Hs)
            ch = Counter(Hs)
            hist.update(ch)
            w = pools[j]["E"][e]
            for v, n in ch.items():
                whist[v] += w * n
            chist.update(Counter(Cs))
            h6hist.update(Counter(H6s))
            joint = Counter(zip(Hs, H6s))
            for (hv, h6v), n in joint.items():
                key = (hv - 6 * h6v, h6v)
                if lo == 0:          # e > 0: entry Delta = 0 is the same-position class
                    if Hs[0] == hv and H6s[0] == h6v:
                        W0[key] += 1
                        n -= 1
                W1[key] += w * n
            mx = max(Hs)
            if mx > best[0]:
                Dl = Hs.index(mx) + lo
                best = (mx, (j, e, Dl, pools[j]["sig"] * Dl + e))
            spots.append((j, e, lo, H, C, H6))
    # independent re-check of random entries, and of the argmax
    for _ in range(SPOT):
        j, e, lo, H, C, H6 = rng.choice(spots)
        Dl = rng.randrange(lo, P)
        assert direct(pools, j, pools[j]["sig"] * Dl + e) == (H[Dl], C[Dl], H6[Dl])
    j, e, Dl, delta = best[1]
    assert direct(pools, j, delta)[0] == best[0]
    tot = sum(hist.values())
    assert tot == nvals
    wtot = sum(whist.values())
    mean = sum(v * n for v, n in hist.items()) / tot
    wmean = sum(v * n for v, n in whist.items()) / wtot
    smax = max(p["sig"] for p in pools)
    smin = min(p["sig"] for p in pools)
    h6max = max(h6hist)
    if kind == "B":
        # coprimality bound: distinct primes dividing delta <= sigma_max * P
        assert h6max <= math.floor(math.log(smax * P) / math.log(smin))
        assert gap0 == 0
    return dict(k=k, kind=kind, P=P, sig=(smin, smax), S=max(p["S"] for p in pools),
                n=tot, max=best[0], arg=best[1], mean=mean, wmean=wmean,
                cmax=max(chist), h6max=h6max, gap0=gap0,
                ge=[sum(n for v, n in hist.items() if v >= t) for t in TS],
                cge=[sum(n for v, n in chist.items() if v >= t) for t in range(1, 6)],
                h6pos=sum(n for v, n in h6hist.items() if v >= 1),
                avgbound=sum(36 / p["sig"] for p in pools), W1=W1, W0=W0)


def usum(r, T, P):
    """Expected number of cross-pool-ww-bad wheel pairs, summed over all pools (Theorem 3 form):
    sum over (Delta>=1,e) of m_j(e) * mubar * b(H) + sum over (Delta=0,e>0) of w * b(H),
    with the (Delta, e) histogram of P_row held fixed and mubar = w(w-1)/P."""
    w, theta = T - 3, T / 2
    mub = w * (w - 1) / P
    rho = r["P"]                  # histogram counts scale like P: use density W1/P_row
    s1 = sum(c / rho * P * mub * math.exp(log_b(h1, h6, mub, theta)) for (h1, h6), c in r["W1"].items())
    s0 = sum(c * w * math.exp(log_b(h1, h6, mub, theta)) for (h1, h6), c in r["W0"].items())
    return s1 + s0


def least_P(r, T):
    lo, hi = 1.0, 1e18
    if usum(r, T, hi) > 0.5:
        return math.inf
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if usum(r, T, mid) <= 0.5:
            hi = mid
        else:
            lo = mid
        if hi / lo < 1 + 1e-6:
            break
    return hi


def worst_P(k, T):
    """DENSITY4_TAIL Theorem 3 with H = 6(k-1): min(Markov, Chernoff)."""
    w, theta = T - 3, T / 2
    H = 6 * (k - 1)
    n = 36 * k * w * w
    return min(n * w * (w - 1) * H / theta, math.e * w * (w - 1) * H / theta * n ** (12 / theta))


def fmt(r):
    j, e, Dl, delta = r["arg"]
    return (f"{r['kind']} k={r['k']:2d} P={r['P']:6d} S={r['S']:5d} sig=[{r['sig'][0]},{r['sig'][1]}]"
            f" n={r['n']} maxH={r['max']} (pool {j + 1}, e={e}, Delta={Dl}, delta={delta})"
            f" maxc={r['cmax']} maxh6={r['h6max']} meanH={r['mean']:.4f} meanH_w={r['wmean']:.4f}"
            f" sum36/sig={r['avgbound']:.4f} frac_h6>0={r['h6pos'] / r['n']:.3e} gap0={r['gap0']}\n"
            f"    #(H>=t) t={TS}: {r['ge']}\n"
            f"    #(c>=t) t=1..5: {r['cge']}")


def main():
    T0 = time.time()
    rng = random.Random("density4_hfree")
    allr = list(greedy(max(KS)))
    check(allr)
    for k in range(1, max(KS) + 1):
        assert 15 * k <= max(D[-1] for D in allr[:k]) <= 150 * k - 34      # Lemma 1 window
    print("# H_j(delta) over every realizable wheel-pair delta (all pools j), layouts A and B")
    print("# A: sigma_j = 2 S_j + 1 (current); B: sigma_j = distinct primes > 2 max S")
    print(f"# t list for #(H>=t): {TS}; spot checks per row: {SPOT} random + argmax")
    rows = [(k, P) for P in PS for k in KS] + BIG
    for k, P in rows:
        for kind in "AB":
            t0 = time.time()
            r = run_row(allr[:k], kind, P, rng)
            print(fmt(r))
            print("    P/T needed (union sum <= 1/2, (Delta,e) density of this row fixed) vs worst case,"
                  " T=" + ",".join(map(str, TT)) + ": "
                  + "  ".join(f"{least_P(r, T) / T:.4g} vs {worst_P(k, T) / T:.4g}" for T in TT),
                  flush=True)
            sys.stderr.write(f"{kind} k={k} P={P} {time.time() - t0:.1f}s\n")
    # span cost of layout B: sigma_max / (2 S_max + 1), k = 1..200
    allr = list(greedy(200))
    worst, Smax = 0.0, 0
    for k in range(1, 201):
        Smax = max(Smax, allr[k - 1][-1])
        sb = primes_above(2 * Smax, k)[-1]
        worst = max(worst, sb / (2 * Smax + 1))
    print(f"# layout B span factor max_k sigma_max/(2 S_k + 1) over k=1..200: {worst:.4f}")
    print(f"# at k=200: S={Smax}, sigma_max={sb}, ratio {sb / (2 * Smax + 1):.4f}")
    sys.stderr.write(f"total {time.time() - T0:.1f}s\n")


if __name__ == "__main__":
    main()
