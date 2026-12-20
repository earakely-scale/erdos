#!/usr/bin/env python3
"""DENSITY4_SLOT (Erdős #530, BOUND part P6q): the common-slot layout sigma = 2*S_max + 1.

DENSITY4_GAP0 §3 proves that giving every pool the common wheel slot sigma = 2*S_max + 1
(instead of sigma_j = 2*S_j + 1) makes the Δ = 0 cross-pool event impossible for every P.
This script builds that layout and measures what it costs.

How the layout is built.  density4_random is imported unchanged.  make_pool_slot below is a
copy of density4_random.make_pool in which only the line `slot = 2 * S + 1` is replaced by
`slot = sigma` (a parameter); every other line is identical.  The slot is not used by any
random draw (labels, positions and the record region are drawn before or independently of it),
so with the same rng seed the common-slot host has exactly the same labels, wheel positions
and record regions as density4_random's host; only the wheel rows (and hence omega, the pool
widths, R and M) change.  S_max is read from a first, unmodified density4_random.make_host
call with the same arguments; the script asserts the labels agree.

(a) fixed: for every row of density4_random.log, the logged (h, P), layout seed 1: the
    common-slot host's M, V, t, t/(MV)^(1/3), max initial load per class, whether it passes the
    initial-load test and the lex replay (density4_random's acceptance test), next to the
    per-pool-slot values parsed from density4_random.log.
(b) search: density4_random.search rerun unchanged with density4_random.make_host pointed at the
    common-slot builder (same h grid and P grid), i.e. the least accepted (h, P) in its order.
Every built host (both parts, every candidate) asserts 0 Δ=0 events, counted directly from the
wheel rows: for each pool j, each pair of rows of pool j at different positions, each of the
36 label pairs, whether the difference lies in diff(D_j') for some j' != j.  For contrast the
same count is printed for the per-pool-slot host at the same (h, P).

Run with assertions on:  python3 -IB density4_slot.py > density4_slot.log
Per-row times go to stderr, so the log is deterministic.
"""
import re
import sys
import time
from itertools import combinations
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_random as d4r  # noqa: E402  (sets up its own sibling paths)
from density4_random import (draw_labels, draw_region, diffs, next_prime, WHEEL_EDGES,  # noqa: E402
                             thresholds, BlockRefiner, initial_loads, end_stats, lex_ok)

ORIG_MAKE_POOL = d4r.make_pool
ORIG_MAKE_HOST = d4r.make_host
ORIG_SEARCH_PRINT = None


def make_pool_slot(rng, T, hh, P, S, used, tused, sigma):
    """density4_random.make_pool with `slot = 2 * S + 1` replaced by `slot = sigma`."""
    w = T - hh
    D = draw_labels(rng, S, used)
    used |= diffs(D)
    S = D[-1]
    slot = sigma                      # the only changed line (was: slot = 2 * S + 1)
    assert slot >= 2 * S + 1
    step = S + 1
    pos = sorted(rng.sample(range(P), w))
    W = slot * max(pos) + S
    qh = next_prime(hh + 1)
    B = [2 * qh * j + j * j % qh for j in range(hh + 1)]
    bw = S + 2 * step * max(B)
    Rr = 2 * bw + 1
    WE = [tuple(sorted(e)) for e in WHEEL_EDGES]
    lengths = [D[y] - D[x] for x, y in WE]
    A_REGION = draw_region(rng, Rr, step * max(B), lengths, tused)
    rho = Rr * max(A_REGION) + bw
    omega = max(W, rho) + rho + 1
    marks, helpers, rows, kind = [], [], [], {}
    for e, d in enumerate(lengths):
        u = Rr * A_REGION[e] + step * max(B)
        marks.append((u, u + d))
        kind[u] = kind[u + d] = ("record", e)
        for j in range(1, hh + 1):
            pr = (u - step * B[j], u + d + step * B[j])
            helpers.append(pr)
            kind[pr[0]] = kind[pr[1]] = ("helper", e)
    for p in pos:
        r = tuple(omega + slot * p + D[x] for x in range(6))
        rows.append(r)
        for v in r:
            kind[v] = ("wheel", p)
    assert len(kind) == 2 * (len(marks) + len(helpers)) + 6 * len(rows)
    return dict(D=D, S=S, pos=pos, marks=marks, helpers=helpers, rows=rows, kind=kind,
                width=max(kind), w=w)


def make_host_common(level, table, k, hh, P, seed):
    """density4_random.make_host with every pool's slot set to 2*S_max + 1."""
    d4r.make_pool = ORIG_MAKE_POOL
    H0 = ORIG_MAKE_HOST(level, table, k, hh, P, seed)
    sigma = 2 * H0["S"] + 1
    try:
        d4r.make_pool = lambda *a: make_pool_slot(*a, sigma=sigma)
        H = ORIG_MAKE_HOST(level, table, k, hh, P, seed)
    finally:
        d4r.make_pool = ORIG_MAKE_POOL
    assert H["labels"] == H0["labels"] and H["S"] == H0["S"]
    assert pool_positions(H) == pool_positions(H0)
    H["sigma"] = sigma
    H["gap0"] = gap0_events(H)
    assert H["gap0"] == (0, 0), f"Δ=0 events in a common-slot layout: {H['gap0']}"
    return H


def pool_positions(H):
    pos = [set() for _ in range(H["k"])]
    for x, kd in H["kind"].items():
        if kd[0] == "wheel":
            pos[kd[1]].add(kd[2])
    return [sorted(p) for p in pos]


def gap0_events(H):
    """(position pairs, (vertex pair, j') incidences) with a Δ=0 cross-pool contribution,
    counted directly on the wheel rows of the built host."""
    dif = [diffs(D) for D in H["labels"]]
    rows_of = [[] for _ in range(H["k"])]
    for r in H["rows"]:
        kd = H["kind"][r[0]]
        assert all(H["kind"][v] == kd for v in r)
        rows_of[kd[1]].append(r)
    n_pos = n_inc = 0
    for j, rows in enumerate(rows_of):
        others = [dif[jp] for jp in range(H["k"]) if jp != j]
        for r1, r2 in combinations(rows, 2):
            hit = 0
            for a in r1:
                for b in r2:
                    hit += sum(1 for ds in others if abs(b - a) in ds)
            n_pos += hit > 0
            n_inc += hit
    return n_pos, n_inc


def rows_from_log(path):
    rows, cur = [], None
    for line in open(path):
        m = re.match(r"random L=(\d+) table=(\w+) k=(\d+) layout_seed=(\d+)", line)
        if m:
            cur = dict(L=int(m[1]), table=m[2], k=int(m[3]), seed=int(m[4]))
            rows.append(cur)
            continue
        m = re.search(r"chosen: T=(\d+) V=(\d+) helpers/record=(\d+) w=(\d+) P=(\d+) S=(\d+) "
                      r"R=(\d+) max_site_M=(\d+)", line)
        if m:
            cur.update(T=int(m[1]), V=int(m[2]), hh=int(m[3]), w=int(m[4]), P=int(m[5]),
                       Smax=int(m[6]), R=int(m[7]), M=int(m[8]))
        m = re.search(r"labels=(\[\[.*\]\])", line)
        if m:
            cur["labels"] = eval(m[1], {"__builtins__": {}})
        m = re.search(r"max initial loads: (.*) \(<T", line)
        if m:
            cur["mx"] = {a: int(b) for a, b in (x.split("=") for x in m[1].split())}
        m = re.search(r"RESULT .*: t=(\d+) M=(\d+) t/\(MV\)\^\(1/3\)=([0-9.]+)", line)
        if m:
            cur.update(t=int(m[1]), ratio=m[3])
            assert int(m[2]) == cur["M"]
            cur["ratio_exact"] = cur["t"] / (cur["M"] * cur["V"]) ** (1 / 3)
            assert f"{cur['ratio_exact']:.4f}" == m[3]
    return rows


CLASSES = ["cross-pool", "region", "wheel_same_position", "wheel_two_positions", "wheel-region"]


def fmt_mx(mx):
    return " ".join(f"{c}={mx.get(c, '-')}" for c in CLASSES)


def measure(H, level, table):
    """Initial loads + lex replay, exactly as density4_random.search accepts a candidate."""
    ref = BlockRefiner(H, level, table)
    bad, mx = initial_loads(ref, H)
    mx = {c.replace(" ", "_"): v for c, v in mx.items()}
    out = dict(M=max(H["host"]), t=len(H["rows"]), mx=mx, bad=len(bad), quads=len(ref.quads))
    if bad:
        out.update(accepted=False, why=f"{len(bad)} pairs with wrong initial load")
        return out
    res = ref.run("lex")
    ef, maxv, V = end_stats(res, level, table)
    ok = maxv < V and lex_ok(H, res)
    out.update(accepted=ok, why="" if ok else f"lex replay fails (max end vertex load {maxv}, V={V})",
               maxv=maxv)
    return out


def main():
    t00 = time.time()
    rows = rows_from_log(HERE / "density4_random.log")
    assert len(rows) == 10
    print("DENSITY4_SLOT: common slot sigma = 2*S_max+1 (P6q); per-pool-slot values from density4_random.log")
    print("(a) fixed: the logged (h, P), layout seed 1")
    for r in rows:
        t0 = time.time()
        L, tb, k, hh, P, sd = r["L"], r["table"], r["k"], r["hh"], r["P"], r["seed"]
        V = r["V"]
        H0 = ORIG_MAKE_HOST(L, tb, k, hh, P, sd)
        assert H0["labels"] == r["labels"] and max(H0["host"]) == r["M"]
        H = make_host_common(L, tb, k, hh, P, sd)
        g0 = gap0_events(H0)
        mres = measure(H, L, tb)
        ratio = mres["t"] / (mres["M"] * V) ** (1 / 3)
        assert mres["t"] == r["t"]
        print(f"L={L} k={k} h={hh} P={P} T={r['T']} V={V} S_j={[D[-1] for D in H['labels']]} "
              f"sigma={H['sigma']} per-pool sigma_j={[2 * D[-1] + 1 for D in H['labels']]}")
        print(f"  per-pool slot (log): t={r['t']} M={r['M']} R={r['R']} ratio={r['ratio']}  "
              f"Δ=0 events (recounted) pos_pairs={g0[0]} incidences={g0[1]}")
        print(f"     loads: {fmt_mx(r['mx'])}")
        print(f"  common slot        : t={mres['t']} M={mres['M']} R={H['R']} ratio={ratio:.4f}  "
              f"Δ=0 events pos_pairs=0 incidences=0 (asserted)")
        print(f"     loads: {fmt_mx(mres['mx'])}")
        print(f"     M_common/M_pool={mres['M'] / r['M']:.4f} ratio_common/ratio_pool="
              f"{ratio / r['ratio_exact']:.4f} initial_quads={mres['quads']} "
              f"accepted={mres['accepted']}{' (' + mres['why'] + ')' if mres['why'] else ''}", flush=True)
        print(f"time (a) L={L} k={k} {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print("(b) search: density4_random.search with make_host -> common slot (same h and P grids)")
    d4r.make_host = make_host_common
    try:
        for r in rows:
            t0 = time.time()
            L, tb, k, sd = r["L"], r["table"], r["k"], r["seed"]
            V = r["V"]
            print(f"search L={L} k={k} (per-pool slot chose h={r['hh']} P={r['P']})", flush=True)
            H, ref, mx, hh = d4r.search(L, tb, k, sd)
            mx = {c.replace(" ", "_"): v for c, v in mx.items()}
            M, t = max(H["host"]), len(H["rows"])
            ratio = t / (M * V) ** (1 / 3)
            print(f"  chosen h={hh} P={H['P']} sigma={H['sigma']} t={t} M={M} ratio={ratio:.4f} "
                  f"(per-pool: P={r['P']} M={r['M']} ratio={r['ratio']}) "
                  f"P_common/P_pool={H['P'] / r['P']:g} ratio_common/ratio_pool={ratio / r['ratio_exact']:.4f}")
            print(f"     loads: {fmt_mx(mx)}", flush=True)
            print(f"time (b) L={L} k={k} {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    finally:
        d4r.make_host = ORIG_MAKE_HOST
    print(f"time total {time.time() - t00:.0f}s", file=sys.stderr)


if __name__ == "__main__":
    main()
