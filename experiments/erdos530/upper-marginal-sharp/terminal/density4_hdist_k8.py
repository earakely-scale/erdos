#!/usr/bin/env python3
"""DENSITY4_HDIST_K8 (Erdős #530, BOUND part P6κ): h6 over every wheel pair at k = 8, L = 6, seeds 1-5.

Layouts: the (h, P) on the "chosen:" lines of density4_hdist_k8_choose.log (seeds 1, 2) and
density4_hdist_k8_choose_s345.log (seeds 3-5) (DENSITY4_SEEDS's first-pass
rule on the sqrt-2 P grid, run by density4_hdist_k8_choose.py). The per-row analysis is
density4_hdist_seeds.main, imported unchanged and pointed at these rows by setting its ROWS, SEEDS
and chosen_rows (monkeypatch only; no copied code). For each row it asserts S and R against the
choose log (the `pass` classification itself is in that log, not re-run here), and Lemma 1 of DENSITY4_HDIST_SEEDS twice:
  * aggregate: density4_hdist_seeds.div_hist == pair_stats's h6 histogram (inside hs.main);
  * per pair (this script): for every wheel pair, #{j' != j : slot_j' | delta} equals the count of
    j' with density4_hdist.decompose(delta) giving Delta >= 1 and e = 0.
At the end it prints the k = 2, 4, 8 trend of the seed-mean h6 >= 1 fraction and of
mean_j sum_{j' != j} 1/slot_j' (k = 2, 4 from density4_hdist_seeds.log, seeds 2-5 there).
stdlib only; run with python3 -IB and assertions on.
"""
import re
import sys
import time
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
_argv, sys.argv = sys.argv, sys.argv[:1]
import density4_hdist as hd  # noqa: E402
import density4_hdist_seeds as hs  # noqa: E402
import density4_random as d4r  # noqa: E402
sys.argv = _argv

L, K = 6, 8
# seeds 1, 2: in-budget replay of step 1; seeds 3-5: committed opt-in run (see density4_hdist_k8_choose.py)
CHOOSE_LOGS = ("density4_hdist_k8_choose.log", "density4_hdist_k8_choose_s345.log")


def chosen_k8():
    out, cur = {}, None
    text = "".join((HERE / f).read_text() for f in CHOOSE_LOGS)
    for line in text.splitlines():
        m = re.match(r"seeds L=(\d+) table=ordinary k=(\d+) layout_seed=(\d+)$", line)
        if m:
            cur = tuple(int(x) for x in m.groups())
            continue
        m = re.match(r"\s+chosen: hh=(\d+) j=\d+ P=(\d+) S=(\d+) R=(\d+) ", line)
        if m and cur is not None:
            assert cur not in out
            out[cur] = tuple(int(x) for x in m.groups())
    return out


def per_pair_lemma1(pools):
    n = 0
    for j, p in enumerate(pools):
        others = [q for i, q in enumerate(pools) if i != j]
        st = p["sites"]
        for a in range(len(st)):
            u = st[a]
            for v in st[a + 1:]:
                d = v - u
                div = sum(1 for q in others if d % q["slot"] == 0)
                dec = 0
                for q in others:
                    Dl, e, m = hd.decompose(d, q)
                    if Dl >= 1 and e == 0:
                        dec += 1
                assert div == dec, (j, u, v)
                n += 1
    return n


def per_slot_rates(pools):
    """For each pool j': (#wheel pairs of other pools with slot_j' | delta) * slot_j' / #those pairs,
    i.e. the observed divisibility rate over the uniform-residue rate 1/slot_j'."""
    out = []
    for i, q in enumerate(pools):
        hit = tot = 0
        for j, p in enumerate(pools):
            if j == i:
                continue
            st = p["sites"]
            for a in range(len(st)):
                for v in st[a + 1:]:
                    tot += 1
                    hit += (v - st[a]) % q["slot"] == 0
        out.append((q["slot"], hit, tot, hit * q["slot"] / tot))
    return out


def gcd_estimate(pools, w):
    """[heuristic] Lemma 3 estimate: same-label pairs (fraction rho = (w-1)/(6w-1)) have slot_j | delta,
    so slot_j' | delta iff slot_j'/g | p - q with g = gcd(slot_j, slot_j'); treat p - q (resp. delta)
    as a uniform residue. Returns (mean_j sum_j' 1/slot_j', corrected mean, #j' per j with slot_j' | slot_j)."""
    import math
    rho = (w - 1) / (6 * w - 1)
    k = len(pools)
    base = corr = 0.0
    divs = []
    for j, p in enumerate(pools):
        a = sum(1 / q["slot"] for i, q in enumerate(pools) if i != j)
        b = sum(math.gcd(p["slot"], q["slot"]) / q["slot"] for i, q in enumerate(pools) if i != j)
        base += a / k
        corr += ((1 - rho) * a + rho * b) / k
        divs.append(sum(1 for i, q in enumerate(pools) if i != j and p["slot"] % q["slot"] == 0))
    return base, corr, divs


def same_label_min_h6(pools):
    """Lemma 3 (b) check: on every same-label two-position pair of pool j (delta = slot_j * (p - q)),
    h6 >= #{j' != j : slot_j' | slot_j}; returns per pool the min h6 over those pairs."""
    out = []
    for j, p in enumerate(pools):
        others = [q["slot"] for i, q in enumerate(pools) if i != j]
        lb = sum(1 for x in others if p["slot"] % x == 0)
        mn = None
        for a in range(len(p["pos"])):
            for b in range(a + 1, len(p["pos"])):
                d = p["slot"] * abs(p["pos"][b] - p["pos"][a])
                h = sum(1 for x in others if d % x == 0)
                assert h >= lb
                mn = h if mn is None else min(mn, h)
        out.append((lb, mn))
    return out


def main():
    t0 = time.time()
    ch = chosen_k8()
    seeds = sorted(s for (l, k, s) in ch if (l, k) == (L, K))
    hhs = {ch[(L, K, s)][0] for s in seeds}
    assert hhs == {hs.HH}, hhs
    print(f"== DENSITY4_HDIST_K8: k={K}, L={L}, layout seeds {seeds} (layouts from density4_hdist_k8_choose.log, seeds 3-5 from density4_hdist_k8_choose_s345.log) ==")
    for s in seeds:
        hh, P, S, R = ch[(L, K, s)]
        H = d4r.make_host(L, "ordinary", K, hh, P, s)
        n = per_pair_lemma1(hd.pools_of(H))
        pools = hd.pools_of(H)
        print(f"seed {s}: P={P}; Lemma 1 per pair: {n} wheel pairs, divisibility count == decompose count")
        print(f"seed {s}: per slot, observed rate of slot | delta over other pools' pairs, times slot: "
              + " ".join(f"{sl}:{hit}/{tot}*{sl}={r:.3f}" for sl, hit, tot, r in per_slot_rates(pools)))
        b0, b1, dv = gcd_estimate(pools, H["w"])
        print(f"seed {s}: [heuristic] sum 1/slot {b0:.6f}; gcd-corrected (Lemma 3) {b1:.6f}; "
              f"per pool #(j' : slot_j' | slot_j) {dv}")
        print(f"seed {s}: same-label two-position pairs, per pool (Lemma 3 lower bound, min h6): {same_label_min_h6(pools)}")
        print(f"seed {s} checked {time.time() - t0:.0f} s", file=sys.stderr, flush=True)
    hs.ROWS = [(L, K)]
    hs.SEEDS = seeds
    hs.chosen_rows = lambda: ch
    import io
    import contextlib
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        hs.main()
    txt = buf.getvalue()
    sys.stdout.write(txt.replace("seeds 2-5", f"k={K} seeds {seeds[0]}-{seeds[-1]}"))
    # trend in k
    rows = []
    for src in ((HERE / "density4_hdist_seeds.log").read_text(), txt):
        for line in src.splitlines():
            m = re.match(r"\s*(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+(\d+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)$", line)
            if m:
                g = m.groups()
                rows.append((int(g[0]), int(g[1]), int(g[2]), int(g[4]), float(g[6]), float(g[7]), float(g[9])))
    print()
    print("== trend in k (L=6; k=2,4 rows are density4_hdist_seeds.log's seeds 2-5) ==")
    print(f"{'k':>3} {'rows':>4} {'max h6':>6} {'mean frac':>10} {'mean S_avg':>10} {'mean sum1/slot':>14} {'frac/ln k':>9}")
    import math
    for k in (2, 4, 8):
        rs = [r for r in rows if r[0] == L and r[1] == k]
        mf = sum(r[4] for r in rs) / len(rs)
        print(f"{k:>3} {len(rs):>4} {max(r[3] for r in rs):>6} {mf:>10.6f} {sum(r[5] for r in rs) / len(rs):>10.2f} "
              f"{sum(r[6] for r in rs) / len(rs):>14.6f} {mf / math.log(k):>9.6f}")
    print(f"done {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
