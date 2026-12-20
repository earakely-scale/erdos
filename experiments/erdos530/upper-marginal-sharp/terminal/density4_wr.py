"""Wheel-region (wr) and region-region (rr) cross loads under a position-independent omega
(Erdős #530, BOUND part P6k; see DENSITY4_WR.md).

DENSITY4_RANDOM's make_pool sets omega = max(W, rho) + rho + 1 with W = slot*max(pos) + S, so
omega depends on the drawn positions. Here omega = max(slot*(P-1) + S, rho) + rho + 1 instead.
Everything else is make_pool's, and the random stream is unchanged (omega is not drawn), so the
layouts of the logged DENSITY4_RANDOM rows are rebuilt with the same rulers, positions and
regions (asserted against density4_random.log).

For every pool j, every wheel pair of pool j (deduplicated by its difference delta) and every
other pool j', the script computes wr_{j'}(delta) and rr_{j'}(delta) by direct counting and
asserts they equal the formulas of DENSITY4_WR.md (Lemma A1: wr = sum over (r, d) of
[delta + r - d in omega + slot*pos]; Lemma B1: the record decomposition of rr) and the bounds
(wr <= 6 n_R, rr <= 20 if slot' step divides delta within one record, else <= 2, cross-record
rr <= 2(h+1)). It also compares the mean of wr over 1000 seeded uniform position draws with the
exact expectation (w/P) C(delta) and the bound 6 n_R w/P, and tabulates max_delta sum_j' rr.

Run: python3 -IB density4_wr.py > density4_wr.log   (assertions must be on; times go to stderr)
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import ast
import math
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_random as d4
from density4_random import draw_labels, draw_region, diffs, next_prime, WHEEL_EDGES, thresholds
from density4_rulers import greedy

DRAWS = 1000


def make_pool_fixed(rng, T, hh, P, S, used, tused, D=None):
    """make_pool with omega = max(slot*(P-1)+S, rho) + rho + 1. With D=None the ruler is drawn
    exactly as make_pool draws it, so the rng stream is the same."""
    w = T - hh
    if D is None:
        D = draw_labels(rng, S, used)
    assert not (diffs(D) & used)
    used |= diffs(D)
    S = D[-1]
    slot = 2 * S + 1
    step = S + 1
    pos = sorted(rng.sample(range(P), w))
    qh = next_prime(hh + 1)
    B = [2 * qh * j + j * j % qh for j in range(hh + 1)]
    assert len({a + b for a in B for b in B}) == (hh + 1) * (hh + 2) // 2   # B Sidon with doubles
    bw = S + 2 * step * max(B)
    Rr = 2 * bw + 1
    WE = [tuple(sorted(e)) for e in WHEEL_EDGES]
    lengths = [D[y] - D[x] for x, y in WE]
    A = draw_region(rng, Rr, step * max(B), lengths, tused)
    rho = Rr * max(A) + bw
    Wmax = slot * (P - 1) + S                 # position-independent
    omega = max(Wmax, rho) + rho + 1
    c = step * max(B)
    region = []
    for e, d in enumerate(lengths):
        u = Rr * A[e] + c
        region += [u - step * b for b in B] + [u + d + step * b for b in B]
    assert len(set(region)) == len(region) == 20 * (hh + 1)
    assert min(region) >= 0 and max(region) <= rho
    wheel = [omega + slot * p + x for p in pos for x in D]
    assert len(set(wheel)) == len(wheel)
    return dict(D=D, S=S, slot=slot, step=step, pos=pos, B=B, bw=bw, Rr=Rr, lengths=lengths, A=A,
                rho=rho, omega=omega, c=c, region=region, wheel=wheel, w=w, hh=hh, P=P,
                width=omega + Wmax)


def logged_labels():
    out, cur = {}, None
    for line in (HERE / "density4_random.log").read_text().splitlines():
        if line.startswith("random L="):
            f = dict(x.split("=") for x in line.split()[1:4])
            cur = (int(f["L"]), f["table"], int(f["k"]))
        elif line.strip().startswith("labels=") and cur:
            out[cur] = ast.literal_eval(line.strip()[7:])
    return out


def layout_logged(level, table, k, hh, P, seed=1):
    T = thresholds(level, table)[3]
    rng = Random(f"density4:{level}:{table}:{k}:{hh}:{P}:{seed}")   # make_host's seed string
    used, tused = set(), set()
    return [make_pool_fixed(rng, T, hh, P, 31, used, tused) for _ in range(k)], T


def layout_greedy(level, table, k, hh, P, seed=1):
    """Greedy rulers (DENSITY4_PROOF Lemma 1) in place of draw_labels; positions, regions drawn."""
    T = thresholds(level, table)[3]
    rng = Random(f"density4_wr:greedy:{level}:{table}:{k}:{hh}:{P}:{seed}")
    used, tused = set(), set()
    return [make_pool_fixed(rng, T, hh, P, 31, used, tused, D=list(D)) for D in greedy(k)], T


def diff_counter(xs, ys=None):
    if ys is None:
        return Counter(abs(a - b) for a, b in combinations(xs, 2))
    return Counter(y - x for x in xs for y in ys)


def rr_formula(pl, delta):
    """Lemma B1: region pairs of one pool at difference delta, from the record structure, plus
    the per-case bound it proves (asserted by the caller)."""
    s, B, Rr, bw, A, L = pl["step"], pl["B"], pl["Rr"], pl["bw"], pl["A"], pl["lengths"]
    tau = [[-s * b for b in B] + [l + s * b for b in B] for l in L]   # offsets from Rr*A_e + c
    a = (delta + bw) // Rr                    # delta = Rr*a + f with -bw <= f <= bw (unique)
    f = delta - Rr * a
    assert -bw <= f <= bw
    if a == 0:                                # same record: B1's case formula, no recount of tau
        BmB = {x - y for x in B for y in B if x > y}            # positive part of B - B
        BpB = Counter(x + y for x in B for y in B)              # ordered B + B multiplicities
        if delta % s == 0:
            n = 20 if delta // s in BmB else 0
        else:
            es = [e for e, l in enumerate(L) if l % s == delta % s]
            assert len(es) <= 1                # the l_e are distinct elements of [1, S]
            n = 0
            if es:
                beta, m = divmod(delta - L[es[0]], s)
                assert m == 0
                n = BpB.get(beta, 0)
                assert n <= 2
        bound = 20 if delta % s == 0 else 2
        return n, bound
    pairs = [(e, e2) for e in range(10) for e2 in range(10) if A[e2] - A[e] == a]
    assert len(pairs) <= 1                    # A is Sidon with doubles
    n = 0
    for e, e2 in pairs:
        t2 = set(tau[e2])
        n += sum(1 for x in tau[e] if x + f in t2)
    return n, 2 * (pl["hh"] + 1)


def wr_C(pl, delta):
    """C(delta) = #{(r, d): delta + r - d = omega + slot*p for some p in 0..P-1}, and the per-position
    weights c(p) (Lemma A1)."""
    cp = Counter()
    om, sl, P = pl["omega"], pl["slot"], pl["P"]
    for r in pl["region"]:
        for x in pl["D"]:
            q, m = divmod(delta + r - x - om, sl)
            if m == 0 and 0 <= q < P:
                cp[q] += 1
    return cp


def analyse(name, pools, T):
    t0 = time.time()
    k = len(pools)
    hh, P, w = pools[0]["hh"], pools[0]["P"], pools[0]["w"]
    nR = 20 * (hh + 1)
    print(f"{name}: k={k} T={T} h={hh} w={w} P={P} n_R={nR} "
          f"S={[pl['S'] for pl in pools]} rho={[pl['rho'] for pl in pools]}", flush=True)
    for pl in pools:                          # Section 1: separation inside a pool
        ww_max = max(pl["wheel"]) - min(pl["wheel"])
        wr_min = min(pl["wheel"]) - max(pl["region"])
        assert wr_min > max(ww_max, pl["rho"]) and pl["omega"] >= 2 * pl["rho"] + 1
        assert pl["width"] <= 2 * max(pl["slot"] * (P - 1) + pl["S"], pl["rho"]) + pl["rho"] + 1 + pl["S"]
    wrC = [diff_counter(pl["region"], pl["wheel"]) for pl in pools]
    rrC = [diff_counter(pl["region"]) for pl in pools]
    wposs = [{pl["omega"] + pl["slot"] * p for p in pl["pos"]} for pl in pools]
    nd = nchk = 0
    wr_max = rr_max = 0
    rr_rows = []
    best = None                               # (C, j, j2, delta) with the largest C(delta)
    for j, pl in enumerate(pools):
        deltas = set(diff_counter(pl["wheel"]))
        nd += len(deltas)
        tot_rr_max, tot_rr_arg, tot_wr_max = 0, None, 0
        for delta in sorted(deltas):
            tot_rr = tot_wr = 0
            for j2, p2 in enumerate(pools):
                if j2 == j:
                    continue
                nchk += 1
                wr = wrC[j2].get(delta, 0)
                lo, hi = p2["omega"] - p2["rho"], p2["omega"] + p2["slot"] * (P - 1) + p2["S"]
                if lo <= delta <= hi:
                    f = sum(1 for r in p2["region"] for x in p2["D"] if delta + r - x in wposs[j2])
                    assert wr == f and wr <= 6 * nR
                    assert p2["S"] < pl["S"]  # Lemma A3: only shorter rulers reach a wheel pair
                    if wr and (best is None or wr > best[0]):
                        best = (wr, j, j2, delta)
                else:
                    assert wr == 0
                rr = rrC[j2].get(delta, 0)
                if delta > p2["rho"]:
                    assert rr == 0
                else:
                    n, bound = rr_formula(p2, delta)
                    assert rr == n and rr <= bound, (rr, n, bound)
                tot_rr += rr
                tot_wr += wr
                wr_max, rr_max = max(wr_max, wr), max(rr_max, rr)
            if tot_rr > tot_rr_max:
                tot_rr_max, tot_rr_arg = tot_rr, delta
            tot_wr_max = max(tot_wr_max, tot_wr)
        # max of sum_j' rr over every realizable delta = slot*D + e (0 <= D < P), not only drawn ones
        tot = Counter()
        for j2, p2 in enumerate(pools):
            if j2 != j:
                tot.update(rrC[j2])
        es = sorted({0} | {s * d for d in diffs(pl["D"]) for s in (1, -1)})
        real_max, real_arg = 0, None
        for dd in sorted(tot):
            ok = any((dd - e) % pl["slot"] == 0 and 0 <= (dd - e) // pl["slot"] < P
                     and ((dd - e) // pl["slot"] >= 1 or e > 0) for e in es)
            if ok and tot[dd] > real_max:
                real_max, real_arg = tot[dd], dd
        npools = (sum(1 for j2 in range(k) if j2 != j and rrC[j2].get(real_arg, 0))
                  if real_arg is not None else 0)
        rr_rows.append((j, pl["S"], tot_rr_max, tot_rr_arg, real_max, real_arg, npools, tot_wr_max))
    print(f"  checked {nd} distinct wheel-pair differences x {k - 1} other pools = {nchk} (delta, j') cases: "
          f"wr and rr equal the formulas, 0 failures; max wr_j'={wr_max} (<= 6n_R={6 * nR}), max rr_j'={rr_max}",
          flush=True)
    for j, S, a, ad, b, bd, npl, wmax in rr_rows:
        print(f"  pool {j} (S={S}): max sum_j' rr over drawn wheel pairs={a} (delta={ad}); "
              f"over all realizable delta={b} (delta={bd}, {npl} pools); max sum_j' wr over drawn pairs={wmax}",
              flush=True)
    if best is not None:                      # Section 3: E wr against 1000 position draws
        _, j, j2, delta = best
        p2 = pools[j2]
        cp = wr_C(p2, delta)
        C = sum(cp.values())
        assert max(cp.values()) <= 6 and C <= 6 * nR
        exact = w * C / P
        rng = Random(f"density4_wr:draws:{name}")
        vals = []
        for _ in range(DRAWS):
            pos = rng.sample(range(P), w)
            vals.append(sum(cp.get(p, 0) for p in pos))
        mean = sum(vals) / DRAWS
        var = sum((v - mean) ** 2 for v in vals) / (DRAWS - 1)
        se = math.sqrt(var / DRAWS)
        assert abs(mean - exact) <= 5 * se + 1e-12 and mean <= 6 * nR * w / P
        mu = exact
        tails = []
        for t in sorted({math.ceil(mu) + 1, math.ceil(2 * mu) + 2, 6}):
            if t <= mu:
                continue
            emp = sum(1 for v in vals if v >= t) / DRAWS
            bnd = math.exp(-mu / 6) * (math.e * mu / t) ** (t / 6)
            assert emp <= bnd + 5 * math.sqrt(max(bnd, 1 / DRAWS) / DRAWS)
            tails.append(f"t={t}: emp={emp:.3f} bound={min(bnd, 1):.3f}")
        print(f"  E wr check (pool {j} pair, pool {j2} = j', delta={delta}, drawn wr={best[0]}): C={C} "
              f"(<= 6n_R={6 * nR}), positions used={len(cp)}, max c(p)={max(cp.values())}; "
              f"exact E=(w/P)C={exact:.5f}, mean of {DRAWS} draws={mean:.5f} (se {se:.5f}), "
              f"bound 6n_Rw/P={6 * nR * w / P:.5f}; " + "; ".join(tails), flush=True)
    else:
        print("  E wr check: no wheel pair of any pool meets another pool's wr window (wr = 0 throughout)",
              flush=True)
    print(f"time {name} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)


ROWS = [  # logged DENSITY4_RANDOM rows with k >= 2: (level, table, k, hh, P)
    (6, "ordinary", 2, 3, 4608), (6, "ordinary", 4, 3, 9216), (6, "ordinary", 8, 3, 9216),
    (8, "ordinary", 2, 3, 65536), (8, "ordinary", 4, 3, 32768),
    (10, "ordinary", 2, 3, 51200), (10, "ordinary", 4, 3, 204800),
]
GREEDY_ROWS = [(6, "ordinary", 8, 3, 9216), (6, "ordinary", 16, 3, 9216)]

if __name__ == "__main__":
    t0 = time.time()
    labs = logged_labels()
    for level, table, k, hh, P in ROWS:
        pools, T = layout_logged(level, table, k, hh, P)
        assert [pl["D"] for pl in pools] == labs[(level, table, k)]   # same rulers as the log
        analyse(f"logged L={level} {table} k={k}", pools, T)
    for level, table, k, hh, P in GREEDY_ROWS:
        pools, T = layout_greedy(level, table, k, hh, P)
        analyse(f"greedy L={level} {table} k={k}", pools, T)
    print(f"time total {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
