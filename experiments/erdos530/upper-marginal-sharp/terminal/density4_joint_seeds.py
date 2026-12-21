"""P6chi2: test (8) of DENSITY4_JOINT on the RANDOM/HOSTM layouts over seeds, and the least
grid P at which no target pair meeting a wheel reaches T. Run with python3 -IB.

Usage: python3 -IB density4_joint_seeds.py FAMILY L k seed [seed ...]
  FAMILY = random  (density4_random.make_host, the RANDOM construction, original omega)
         | greedy  (density4_wr.layout_greedy, HOSTM's greedy rulers, WR's omega, host_M placement)
       python3 -IB density4_joint_seeds.py --test8 IMAX FAMILY L k seed [seed ...]
  (test (8) only, at every P = T*2^i, i = 0..IMAX; no loads -- the cheap mode used at k=16)
Prints one deterministic block per (row, seed); time and RSS go to stderr.

Load of a pair = number of additive four-sets of distinct host sites containing it (the count
used by density4_joint.direct_counts).  Within a pool, for a pair at difference d and sum s:
  load = #{other pairs at difference d in any pool, disjoint from the target} + #{other pairs of
  the same pool with sum s}.
Across pools i != j the only four-sets have two sites in each pool with equal signed
differences; we enumerate them by common difference and credit all four cross pairs.
At a grid P where some within-pool target already reaches T, the cross-pool count is skipped
(that P fails regardless); it is always done at a P where every within-pool target passes.
Pool separation (every cross-pool difference exceeds every within-pool difference and
cross-pool sums are unmatched) is asserted from the coordinates.
"""

import math
import resource
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_joint as joint  # noqa: F401  (imported per the task; its checks are not rerun)
import density4_random as d4
import density4_wr as wr

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HH = 3
GRID = range(0, 16)          # P = T * 2^i


def pools_random(L, k, P, seed):
    H = d4.make_host(L, "ordinary", k, HH, P, seed)
    out = []
    for b, blk in enumerate(H["blocks"]):
        sites = {}
        for v in blk:
            kd = H["kind"][v]
            sites[v] = ("W", kd[2]) if kd[0] == "wheel" else ("R", None)
        out.append(dict(sites=sites, D=H["labels"][b], step=H["labels"][b][-1] + 1))
    return out, H["T"], H["w"]


def pools_greedy(L, k, P, seed):
    """HOSTM placement (density4_steps.host_M): pool j at offset 1 + R*a_j with common
    R = 2*max(width) + 1 and Sidon indices a_j = 2qj + (j^2 mod q), q = next_prime(k).
    The Sidon indices make every additive four-set across pools a two-pool equal-difference
    match, which is exactly what loads() counts."""
    pls, T = wr.layout_greedy(L, "ordinary", k, HH, P, seed)
    R = 2 * max(pl["width"] for pl in pls) + 1
    q = d4.next_prime(k)
    idx = [2 * q * i + i * i % q for i in range(k)]
    out = []
    for a, pl in zip(idx, pls):
        shift = 1 + R * a
        sites = {shift + r: ("R", None) for r in pl["region"]}
        for p in pl["pos"]:
            for x in pl["D"]:
                sites[shift + pl["omega"] + pl["slot"] * p + x] = ("W", p)
        assert len(sites) == 20 * (HH + 1) + 6 * pl["w"]
        assert max(sites) <= shift + pl["width"]
        out.append(dict(sites=sites, D=pl["D"], step=pl["step"]))
    return out, T, T - HH


FAMILIES = {"random": pools_random, "greedy": pools_greedy}


def test8(pools, T, w):
    """B_j(g) = w-1 + sum_i rr_i(g) for g in diff(D_j). Returns max B, failures with causes."""
    rr = [Counter(abs(a - b) for a, b in combinations(sorted(v for v, kd in pl["sites"].items()
                                                              if kd[0] == "R"), 2)) for pl in pools]
    best, fails = (0, None), []
    for j, pl in enumerate(pools):
        for g in sorted(d4.diffs(pl["D"])):
            parts = [(i, rr[i][g]) for i in range(len(pools)) if rr[i][g]]
            B = w - 1 + sum(c for _, c in parts)
            if (B, ) > best[:1]:
                best = (B, (j, g))
            if B >= T:
                cause = [(i, c, "step-multiple" if g % pools[i]["step"] == 0 else "other")
                         for i, c in parts]
                fails.append((j, g, B, cause))
    return best, fails


def loads(pools, T):
    """Max load over pairs meeting a wheel, and the number reaching T, by class."""
    spans = []
    for pl in pools:
        xs = sorted(pl["sites"])
        spans.append((xs[0], xs[-1]))
    for (a0, a1), (b0, b1) in zip(spans, spans[1:]):
        width = max(s1 - s0 for s0, s1 in spans)
        assert b0 - a1 > width and b0 > a1            # pools are ordered and separated
    diff_all = Counter()
    per_pool = []
    for pl in pools:
        xs = sorted(pl["sites"])
        dc = defaultdict(list)                       # signed difference -> list of (lo, hi)
        sc = Counter()
        for a, b in combinations(xs, 2):
            dc[b - a].append((a, b))
            sc[a + b] += 1
        per_pool.append((xs, dc, sc))
        for d, lst in dc.items():
            diff_all[d] += len(lst)
    stats = Counter()
    best = {}

    def note(cls, load, pair):
        stats[cls, "n"] += 1
        if load >= T:
            stats[cls, "bad"] += 1
        if cls not in best or (-load, pair) < (-best[cls][0], best[cls][1]):
            best[cls] = (load, pair)

    for pl, (xs, dc, sc) in zip(pools, per_pool):
        S = pl["sites"]
        for a, b in combinations(xs, 2):
            ka, kb = S[a], S[b]
            if ka[0] != "W" and kb[0] != "W":
                continue
            d = b - a
            load = diff_all[d] - 1 - ((b + d) in S) - ((a - d) in S) + sc[a + b] - 1
            if ka[0] == kb[0] == "W":
                cls = "WWsame" if ka[1] == kb[1] else "WWtwo"
            else:
                cls = "WR"
            note(cls, load, (a, b))
    if any(v for (c, kind), v in stats.items() if kind == "bad"):
        return stats, best, False        # this P already fails; cross-pool count skipped
    cross = Counter()
    for (pi, (xi, di, _)), (pj, (xj, dj, _)) in combinations(enumerate(per_pool), 2):
        for d in di.keys() & dj.keys():
            for a, b in di[d]:
                for c, e in dj[d]:
                    # a + e = b + c: cross pairs (a,c),(a,e),(b,c),(b,e) all lie in the four-set
                    cross[a, c] += 1; cross[a, e] += 1; cross[b, c] += 1; cross[b, e] += 1
    is_w = {v: kd[0] == "W" for pl in pools for v, kd in pl["sites"].items()}
    for (u, v), load in cross.items():
        wu, wv = is_w[u], is_w[v]
        if wu or wv:
            cls = "xWW" if wu and wv else "xWR"
            if load >= T:
                stats[cls, "bad"] += 1
            if cls not in best or (-load, (u, v)) < (-best[cls][0], best[cls][1]):
                best[cls] = (load, (u, v))
    return stats, best, True


def run(fam, L, k, seed):
    t0 = time.time()
    T = L * L
    first = None
    print(f"== {fam} L={L} k={k} seed={seed} T={T}", flush=True)
    worst8 = (0, None)
    for i in GRID:
        P = T << i
        pools, T_, w = FAMILIES[fam](L, k, P, seed)
        assert T_ == T and P >= w
        b8, fails = test8(pools, T, w)
        worst8 = max(worst8, (b8[0], (P,) + b8[1]))
        stats, best, crossed = loads(pools, T)
        bad = sum(v for (c, kind), v in stats.items() if kind == "bad")
        mx = " ".join(f"{c}={best[c][0]}" for c in ("WR", "WWsame", "WWtwo", "xWR", "xWW") if c in best)
        if not crossed:
            mx += " (cross-pool skipped: within-pool targets already reach T)"
        badc = " ".join(f"{c}:{v}" for (c, kind), v in sorted(stats.items()) if kind == "bad")
        print(f"  P={P} (T*2^{i}) test8 maxB={b8[0]}/{T} at (j,g)={b8[1]} fails={len(fails)} | "
              f"max loads {mx} | bad={bad} {badc}", flush=True)
        for j, g, B, cause in fails:
            print(f"    test8 FAIL pool={j} g={g} B={B} rr_by_pool={cause}", flush=True)
        if bad == 0 and first is None:
            first = P
            print(f"    first passing grid P={P}", flush=True)
        elif first is not None:
            print(f"    next grid point after first pass: {'pass' if bad == 0 else 'FAIL'}", flush=True)
            break
    print(f"  RESULT {fam} L={L} k={k} seed={seed}: least grid P={first} "
          f"(P/T={first // T if first else None}) max test8 B/T={worst8[0]}/{T} at (P,j,g)={worst8[1]}",
          flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {fam} L={L} k={k} seed={seed} {time.time() - t0:.1f}s maxrss {rss} KiB",
          file=sys.stderr, flush=True)
    return first


def run_test8(fam, L, k, seed, imax):
    """Test (8) alone at P = T*2^i, i = 0..imax (make_host only, no loads)."""
    t0 = time.time()
    T = L * L
    print(f"== test8-only {fam} L={L} k={k} seed={seed} T={T} i=0..{imax}", flush=True)
    failing = []
    for i in range(imax + 1):
        P = T << i
        pools, T_, w = FAMILIES[fam](L, k, P, seed)
        assert T_ == T and P >= w
        b8, fails = test8(pools, T, w)
        print(f"  P={P} (T*2^{i}) test8 maxB={b8[0]}/{T} at (j,g)={b8[1]} fails={len(fails)}", flush=True)
        for j, g, B, cause in fails:
            print(f"    test8 FAIL pool={j} g={g} B={B} rr_by_pool={cause}", flush=True)
        if fails:
            failing.append(P)
    print(f"  RESULT8 {fam} L={L} k={k} seed={seed}: test8 fails at {len(failing)}/{imax + 1} grid P "
          f"{failing}", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time test8 {fam} L={L} k={k} seed={seed} {time.time() - t0:.1f}s maxrss {rss} KiB",
          file=sys.stderr, flush=True)


if __name__ == "__main__":
    args = sys.argv[1:]
    imax = None
    if args[:1] == ["--test8"]:
        imax, args = int(args[1]), args[2:]
    fam, L, k, *seeds = args
    for s in seeds:
        if imax is None:
            run(fam, int(L), int(k), int(s))
        else:
            run_test8(fam, int(L), int(k), int(s), imax)
