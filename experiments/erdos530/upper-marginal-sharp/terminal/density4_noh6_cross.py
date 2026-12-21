#!/usr/bin/env python3
"""DENSITY4_NOH6_CROSS (Erdős #530, BOUND part P6η): how often the cross-pool region term
sum_{i != j} R_i(e) of DENSITY4_NOH6_SPLIT's same-position load formula is positive.

For each of the 7 NOH6 rows (h=3) at density4_random's accepted P, seeds 1..30, and two position
rules (NOH6 as in density4_noh6.make_host; NOH6 + density4_noh6_mono's midpoint rule A_j(p) <= 1),
the host is built with density4_noh6.make_host (unchanged; the midpoint rule is patched in as
density4_noh6_mono does) and every same-position wheel pair gets the load
    (w - 1) + 2 A_j(p) + [e wheel-edge length in j] + sum_{i != j} R_i(e)
(DENSITY4_NOH6_SPLIT, "The exact load"), with R_i counted by density4_noh6_split.region_differences.
Also asserted on every pair: R_i(e) = 2 * #records_i * [e = (S_i + 1) * delta, delta in diff(B)]
+ #{records of length d, ordered (a, b) != (0, 0): e = d + (S_i + 1)(B_a + B_b)}, the closed form proved in DENSITY4_NOH6_CROSS.md under its hypothesis S_j < bw_i + 1 for all pools i != j (also asserted), and (between the two rules) identical labels and regions.
Cross-check: the formula against the four-set index (density4_random.BlockRefiner) on every
same-position pair of the first 3 (row, seed) cases with a positive term under each rule, and SPLIT's
seed 7 (6,8) witness (33 pairs, max 20).
stdlib only; run with python3 -IB and assertions on. (row, seed) jobs run in a process pool
(NPROC, default all CPUs); the output order and text do not depend on it. `density4_noh6_cross.py L k` runs one row (the
index checks then go to that row's first positive cases; the committed log is the full run).
"""
import multiprocessing as mp
import os
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_noh6_mono as mono  # noqa: E402  (imports density4_noh6 with sys.argv guarded)
import density4_noh6_split as split  # noqa: E402
n6, d4r = mono.n6, mono.d4r

HH = 3
SEEDS = range(1, 31)
NOH6_DRAW = n6.draw_positions
RULES = [("NOH6", NOH6_DRAW), ("NOH6+mid", mono.draw_positions_mid)]
EDGE_IDX = {tuple(sorted(e)) for e in mono.WHEEL_EDGES}
N_CHECK = 3
NPROC = int(os.environ.get("NPROC", os.cpu_count() or 1))
ROWS = mono.ROWS if len(sys.argv) < 3 else [(int(sys.argv[1]), int(sys.argv[2]))]


def helper_B(hh):
    qh = n6.next_prime(hh + 1)
    return [2 * qh * j + j * j % qh for j in range(hh + 1)]


def survey(H, k):
    """Per-pair formula; returns stats and the list of (row, a, b, x, y, formula) for checking."""
    w, T, kind = H["w"], H["T"], H["kind"]
    rc = split.region_differences(H)
    B = helper_B(H["hh"])
    dB = {abs(a - b) for a, b in combinations(B, 2)}
    nrec = len(H["marks"]) // k
    S = [D[-1] for D in H["labels"]]
    # Lemma 1's hypothesis: e <= S_j < bw_i + 1 = 69 (S_i + 1) for all pools i != j (bw_i = S_i + 2 (S_i + 1) max B,
    # density4_random.make_pool), so sites of different records of pool i are more than e apart
    assert max(B) == 34
    assert all(S[j] < S[i] + 2 * (S[i] + 1) * max(B) + 1 for i in range(k) for j in range(k) if i != j), S
    cent = [mono.ap_centres(p) for p in mono.pos_lists(H, k)]
    # closed form (DENSITY4_NOH6_CROSS.md, Lemma 1): same side of a record, s_i*|B_a - B_b|, twice per
    # record; across the two sides of a record of length d, d + s_i*(B_a + B_b), ordered (a, b) != (0, 0)
    same = [Counter({(S[i] + 1) * d: 2 * nrec for d in dB}) for i in range(k)]
    across = []
    for i, D in enumerate(H["labels"]):
        c = Counter()
        for x_, y_ in mono.WHEEL_EDGES:
            d = abs(D[y_] - D[x_])
            for ba in B:
                for bb in B:
                    if ba or bb:
                        c[d + (S[i] + 1) * (ba + bb)] += 1
        across.append(c)
    n_same = n_across = 0
    pos_n = n_pairs = 0
    mx_extra = mx_load = 0
    by_pool = Counter()
    pairs = []
    for r in H["rows"]:
        _, j, p = kind[r[0]]
        for a, b in combinations(range(6), 2):
            x, y = r[a], r[b]
            e = y - x
            extra = sum(rc[i][e] for i in range(k) if i != j)
            closed = sum(same[i].get(e, 0) + across[i].get(e, 0) for i in range(k) if i != j)
            assert extra == closed, (j, e, extra, closed)
            load = w - 1 + 2 * cent[j][p] + int((a, b) in EDGE_IDX) + extra
            n_pairs += 1
            if extra:
                n_same += sum(same[i].get(e, 0) for i in range(k) if i != j)
                n_across += sum(across[i].get(e, 0) for i in range(k) if i != j)
                pos_n += 1
                by_pool[j] += 1
            mx_extra = max(mx_extra, extra)
            mx_load = max(mx_load, load)
            pairs.append((x, y, load))
    assert n_pairs == 15 * k * w
    return dict(pos=pos_n, mx_extra=mx_extra, mx_load=mx_load, T=T, w=w, pools=dict(by_pool), same=n_same, across=n_across,
                maxA=max(max(c.values()) for c in cent)), pairs, rc


def index_check(H, pairs):
    ref = d4r.BlockRefiner(H, H["level"], "ordinary")
    for x, y, load in pairs:
        assert len(ref.by_pair[x, y]) == load, (x, y, load, len(ref.by_pair[x, y]))
    return len(pairs)


RANDOM_MAKE_POOL = d4r.make_pool
POOL_CACHE = {}


def build(L, k, P, seed, draw):
    """density4_noh6.make_host with `draw` as its position rule. make_host draws the k original pools
    (labels, regions) from its own rng before any position is drawn, so they do not depend on the
    rule; the second build of a (L, k, P, seed) replays them from a cache (same objects, same order,
    and the same updates of `used`/`tused`) instead of redrawing them, which halves the run time."""
    key = (L, k, P, seed)
    calls = []

    def cached_make_pool(rng, T, hh, P_, S, used, tused):
        n = len(calls)
        if key in POOL_CACHE:
            pl, u_add, t_add = POOL_CACHE[key][n]
            used |= u_add
            tused |= t_add
        else:
            u0, t0 = set(used), set(tused)
            pl = RANDOM_MAKE_POOL(rng, T, hh, P_, S, used, tused)
            calls.append((pl, used - u0, tused - t0))
            return pl
        calls.append(None)
        return pl

    d4r.make_pool = cached_make_pool
    n6.draw_positions = draw
    H = n6.make_host(L, "ordinary", k, HH, P, seed)
    n6.draw_positions = NOH6_DRAW
    d4r.make_pool = RANDOM_MAKE_POOL
    if key not in POOL_CACHE:
        assert len(calls) == k
        POOL_CACHE.clear()
        POOL_CACHE[key] = calls
    H["level"] = L
    rule = H["noh6"]
    for i, pos in enumerate(mono.pos_lists(H, k)):
        assert pos == rule["pos"][i] and len(pos) == H["w"] >= 2
        for j, prime in enumerate(rule["u"]):
            if i != j:
                assert len({p % prime for p in pos}) == H["w"]
    return H


def seed_job(job):
    """One (row, seed): both rules on the same pools. Returns the two stats dicts."""
    L, k, P, seed = job
    out, rcs = [], []
    for name, draw in RULES:
        H = build(L, k, P, seed, draw)
        st, pairs, rc = survey(H, k)
        rcs.append((rc, H["labels"]))
        out.append(st)
    assert rcs[0] == rcs[1], "labels/regions differ between the two rules"
    POOL_CACHE.clear()
    return job, out


def check_job(job):
    """Index check of one (row, seed, rule): rebuilds the host and compares against the four-set index."""
    L, k, P, seed, r = job
    H = build(L, k, P, seed, RULES[r][1])
    st, pairs, _ = survey(H, k)
    POOL_CACHE.clear()
    return job, index_check(H, pairs), st["pos"]


def split_job(_):
    st, pairs, _ = survey(build(6, 8, 4608, 7, NOH6_DRAW), 8)
    POOL_CACHE.clear()
    return st


def main():
    ref = n6.logged_random()
    t_start = time.time()
    table = []
    jobs = [(L, k, ref[(L, k)]["P"], seed) for L, k in ROWS for seed in SEEDS]
    # largest k first so the slow (6, 8) row spreads over the workers
    order = sorted(jobs, key=lambda j: -j[1])
    with mp.get_context("fork").Pool(NPROC) as pool:
        split_res = pool.apply_async(split_job, (None,)) if (6, 8) in ROWS else None
        res = {}
        for job, out in pool.imap_unordered(seed_job, order):
            res[job] = out
            print(f"done {job}: {time.time() - t_start:.0f}s", file=sys.stderr, flush=True)
        # index checks: the first N_CHECK (row, seed) cases in run order with a positive term, per rule
        cj = []
        for r in range(len(RULES)):
            cj += [j + (r,) for j in jobs if res[j][r]["pos"]][:N_CHECK]
        checks = {}
        for job, n, pos in pool.imap_unordered(check_job, cj):
            checks[job] = (n, pos)
            print(f"checked {job}: {time.time() - t_start:.0f}s", file=sys.stderr, flush=True)
        st = split_res.get() if split_res else None
    print("DENSITY4_NOH6_CROSS: same-position pairs with sum_{i!=j} R_i(e) > 0, h=3, "
          "density4_random's P, seeds 1-30")
    print("closed form R_i(e) = 2*#records_i*[e/(S_i+1) in diff(B)] + #{records d, (a,b) != (0,0): d+(S_i+1)(B_a+B_b) = e}, B =", helper_B(HH),
          "ASSERTED on every pair")
    if st is not None:
        # DENSITY4_NOH6_SPLIT's witness host is at P=4608 (not density4_random's P for (6,8))
        assert st["pos"] == 33 and st["mx_extra"] == 20
        print(f"SPLIT witness reproduced: (6,8) P=4608 seed 7 NOH6 has {st['pos']} pairs with cross > 0, "
              f"max cross {st['mx_extra']}, max load {st['mx_load']} (same-side {st['same']}, across {st['across']})")
    for L, k in ROWS:
        P = ref[(L, k)]["P"]
        print(f"row L={L} k={k} P={P}")
        for seed in SEEDS:
            job = (L, k, P, seed)
            for r, (name, _) in enumerate(RULES):
                if job + (r,) in checks:
                    n, pos = checks[job + (r,)]
                    print(f"  INDEX CHECK {name} L={L} k={k} seed={seed}: formula == four-set index "
                          f"on all {n} same-position pairs ({pos} with positive cross term)")
            a, m = res[job]
            assert a["pos"] == m["pos"] and a["mx_extra"] == m["mx_extra"]
            table.append((L, k, seed, a, m))
            print(f"  seed={seed:2d} T={a['T']} w={a['w']} | cross>0 pairs={a['pos']} max cross="
                  f"{a['mx_extra']} (same-side {a['same']}, across {a['across']}) pools={a['pools']} | NOH6: maxA={a['maxA']} max load={a['mx_load']}"
                  f"{' >=T' if a['mx_load'] >= a['T'] else ''} | +mid: maxA={m['maxA']} max load="
                  f"{m['mx_load']}{' >=T' if m['mx_load'] >= m['T'] else ''}")
    if ROWS == mono.ROWS:
        assert all(sum(1 for c in checks if c[4] == r) >= N_CHECK for r in range(len(RULES))), checks
    print("SUMMARY L k | seeds with cross>0 | pairs with cross>0 (total over seeds) | max cross | "
          "NOH6 seeds max load>=T | +mid seeds max load>=T | +mid seeds >=T only via cross | "
          "+mid max load - T")
    for L, k in ROWS:
        rows = [(s, a, m) for L2, k2, s, a, m in table if (L2, k2) == (L, k)]
        T = rows[0][1]["T"]
        npos = sum(1 for _, a, _ in rows if a["pos"])
        tot = sum(a["pos"] for _, a, _ in rows)
        mxc = max(a["mx_extra"] for _, a, _ in rows)
        bad_a = sum(1 for _, a, _ in rows if a["mx_load"] >= T)
        bad_m = sum(1 for _, _, m in rows if m["mx_load"] >= T)
        # under the midpoint rule, within-pool load <= w + 2 < T (T = w + 3), so >= T needs cross > 0
        via = sum(1 for _, _, m in rows if m["mx_load"] >= T and m["mx_extra"] > 0)
        assert via == bad_m and T == rows[0][1]["w"] + HH
        mm = max(m["mx_load"] for _, _, m in rows) - T
        print(f"  {L} {k} | {npos}/30 | {tot} | {mxc} | {bad_a}/30 | {bad_m}/30 | {via} | {mm:+d}")
    print(f"total time {time.time() - t_start:.0f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
