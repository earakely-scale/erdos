#!/usr/bin/env python3
"""DENSITY4_HDIST_SEEDS (Erdős #530, BOUND part P6z): does DENSITY4_HDIST's h6 concentration
(max h6 <= 2, h6>=1 fraction O(k/S)) hold over layout seeds 2-5?

For each (L, k) in ROWS and layout seed 2..5, the layout is the one DENSITY4_SEEDS chose:
density4_random.make_host(L, 'ordinary', k, h=3, P, seed) at the P on density4_seeds.log's
"chosen:" line. The script asserts that P, S = max S_j and R match that line.
Every wheel pair of every pool (k*C(6w,2), asserted) is classified by density4_hdist.pair_stats
(imported unchanged): h6 = #pools j' != j with Delta_j' >= 1 and delta == 0 mod slot_j'.
Reported per row: the h6 histogram (all / same-position / two-position pairs), max h6, the h6>=1
fraction, S_avg = mean_j S_j, and fraction * S_avg / k. Lemma 1 of the note (h6(pi) = #{j' != j :
slot_j' divides delta}) is checked in aggregate: the histogram of a second, site-based count over every
pair (div_hist) must equal pair_stats's h6 histogram (not a per-pair comparison); every pair with
h6 >= 3 is printed with a direct check of each j'. The [heuristic] column mean_j sum_{j'!=j} 1/slot_j' is
printed beside the measured fraction.
stdlib only; run with python3 -IB and assertions on.
"""
import math
import re
import sys
import time
from collections import Counter
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
_argv, sys.argv = sys.argv, sys.argv[:1]   # density4_hdist reads sys.argv at import time
import density4_hdist as hd  # noqa: E402
import density4_random as d4r  # noqa: E402
import density4_seeds as d4s  # noqa: E402,F401  (imported unchanged; its log is the source of the P values)
sys.argv = _argv

ROWS = [(6, 2), (6, 4), (8, 2), (8, 4)]
SEEDS = range(2, 6)
HH = 3


def chosen_rows():
    out, cur = {}, None
    for line in (HERE / "density4_seeds.log").read_text().splitlines():
        m = re.match(r"seeds L=(\d+) table=ordinary k=(\d+) layout_seed=(\d+)$", line)
        if m:
            cur = tuple(int(x) for x in m.groups())
            continue
        m = re.match(r"\s+chosen: hh=(\d+) j=\d+ P=(\d+) S=(\d+) R=(\d+) ", line)
        if m and cur is not None:
            assert cur not in out
            out[cur] = tuple(int(x) for x in m.groups())
    return out


def witnesses(pools, r, nmax):
    """Up to nmax wheel pairs (u < v sites of one pool j) with h6 >= r, found by direct scan of the sites.
    For each, assert per j': slot_j' | delta, Delta_j' = delta/slot_j' >= 1, and ww_j'(delta) = 6 N_j'(Delta)
    counted directly from the sites."""
    out = []
    for j, p in enumerate(pools):
        for a in range(len(p["sites"])):
            u = p["sites"][a]
            for v in p["sites"][a + 1:]:
                delta = v - u
                hit = [i for i, q in enumerate(pools) if i != j and delta % q["slot"] == 0 and delta // q["slot"] >= 1]
                if len(hit) < r:
                    continue
                parts = []
                for i in hit:
                    q = pools[i]
                    Dl, e, m = hd.decompose(delta, q)
                    assert e == 0 and m == 6 and Dl == delta // q["slot"] >= 1
                    N = sum(1 for x in q["pos"] if x + Dl in q["posset"])
                    direct = sum(1 for x in q["sites"] if x + delta in q["siteset"])
                    assert direct == 6 * N
                    parts.append(f"j'={i}:(slot={q['slot']},Delta={Dl},N={N},ww={direct})")
                gp, dd = divmod(delta + p["S"], p["slot"])
                out.append(f"pool {j} sites ({u},{v}) delta={delta} = {p['slot']}*{gp}{dd - p['S']:+d} h6={len(hit)} | "
                           + " ".join(parts))
                if len(out) >= nmax:
                    return out
    assert out
    return out


def div_hist(pools):
    """Histogram over every wheel pair (u < v sites of one pool j) of #{j' != j : slot_j' divides v - u}
    (DENSITY4_HDIST_SEEDS.md Lemma 1 says this is h6)."""
    hist = Counter()
    for j, p in enumerate(pools):
        sl = [q["slot"] for i, q in enumerate(pools) if i != j]
        st = p["sites"]
        for a in range(len(st)):
            u = st[a]
            for v in st[a + 1:]:
                d = v - u
                hist[sum(1 for x in sl if d % x == 0)] += 1
    return hist


def main():
    t0 = time.time()
    ch = chosen_rows()
    print("== DENSITY4_HDIST_SEEDS: h6 over every wheel pair of DENSITY4_SEEDS's chosen layouts, seeds 2-5 (h=3) ==")
    print("h6(pi) = #{j' != j : Delta_j' >= 1, e_j' = 0}; pairs enumerated by density4_hdist.pair_stats")
    summary = []
    for L, k in ROWS:
        for seed in SEEDS:
            hh, P, S_log, R_log = ch[(L, k, seed)]
            assert hh == HH
            H = d4r.make_host(L, "ordinary", k, HH, P, seed)
            assert H["S"] == S_log and H["R"] == R_log, (L, k, seed, H["S"], S_log, H["R"], R_log)
            pools = hd.pools_of(H)
            for pl in pools:
                pl["w_same"] = len(pl["pos"])
            dist = Counter()
            g0 = 0
            for j in range(k):
                c, z = hd.pair_stats(pools, j)
                dist.update(c)
                g0 += z
            w = H["w"]
            npairs = sum(dist.values())
            assert npairs == k * math.comb(6 * w, 2), (npairs, k, w)
            Ss = [pl["S"] for pl in pools]
            Savg = sum(Ss) / k
            print()
            print(f"-- L={L} k={k} seed={seed} P={P} T={H['T']} w={w} S_j={Ss} slots={[pl['slot'] for pl in pools]} "
                  f"(P, S, R match density4_seeds.log: True)")
            print(f"   wheel pairs: {npairs} = k*C(6w,2); Delta=0 incidences (excluded): {g0}")
            for name, sel in (("all", None), ("same-position", True), ("two-position", False)):
                hist = Counter()
                for (h1, h6, s), c in dist.items():
                    if sel is None or s == sel:
                        hist[h6] += c
                n = sum(hist.values())
                f = sum(c for h6, c in hist.items() if h6 >= 1) / n
                print(f"   {name:>13} pairs {n}: h6 histogram " + " ".join(f"{x}:{hist[x]}" for x in sorted(hist))
                      + f"; fraction h6>=1 {f:.6f}")
            all6 = Counter()
            for (h1, h6, s), c in dist.items():
                all6[h6] += c
            assert div_hist(pools) == all6, (L, k, seed)   # Lemma 1, aggregate histogram check
            mx = max(all6)
            frac = sum(c for x, c in all6.items() if x >= 1) / npairs
            slots = [pl["slot"] for pl in pools]
            print(f"   slots distinct: {len(set(slots)) == k}; pairwise gcds of slots: "
                  + " ".join(f"{a}:{b}:{math.gcd(slots[a], slots[b])}" for a in range(k) for b in range(a + 1, k)))
            pred = sum(sum(1 / q["slot"] for i, q in enumerate(pools) if i != j) for j in range(k)) / k
            print(f"   [heuristic] mean_j sum_(j' != j) 1/slot_j' = {pred:.6f} (union-bound estimate of the h6>=1 fraction)")
            if mx >= 3:
                print("   witness pairs with h6 >= 3 (from the wheel sites; each j' checked directly):")
                for wit in witnesses(pools, 3, 10):
                    print("    " + wit)
            print(f"   max h6 {mx}; fraction h6>=1 {frac:.6f}; S_avg {Savg:.2f}; fraction*S_avg/k {frac * Savg / k:.4f}")
            summary.append((L, k, seed, P, mx, frac, Savg, frac * Savg / k, all6.get(2, 0), pred))
            print(f"row L={L} k={k} seed={seed} done {time.time() - t0:.0f} s", file=sys.stderr, flush=True)
    print()
    print("== summary ==")
    print(f"{'L':>3} {'k':>3} {'seed':>4} {'P':>6} {'max h6':>6} {'#h6=2':>6} {'frac h6>=1':>11} {'S_avg':>7} {'frac*S_avg/k':>12} {'sum 1/slot':>10}")
    for L, k, seed, P, mx, f, Sa, r, n2, pr in summary:
        print(f"{L:>3} {k:>3} {seed:>4} {P:>6} {mx:>6} {n2:>6} {f:>11.6f} {Sa:>7.2f} {r:>12.4f} {pr:>10.6f}")
    print(f"overall max h6: {max(s[4] for s in summary)}; frac*S_avg/k range: "
          f"{min(s[7] for s in summary):.4f}-{max(s[7] for s in summary):.4f}")
    print(f"done {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
