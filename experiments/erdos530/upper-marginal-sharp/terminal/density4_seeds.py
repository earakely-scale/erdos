"""DENSITY4_RANDOM follow-up (Erdős #530, BOUND part P6c): layout seeds and a finer P grid.

Imports density4_random's builders unchanged. For each (L, table, k) row and layout seed 1..5:

* the P grid is P_j = floor(T * 2^(4 + j/2)), j = 0..2*(P_LAST-P_FIRST)-2, a factor sqrt(2) per step;
  its even steps are exactly density4_random's grid T * 2^i, 4 <= i < 12;
* h runs over density4_random.HH_GRID; for each h the grid is scanned in order and every candidate
  is classified as `load:<n>` (n pairs with wrong initial load), `lex` (initial loads fine, lex
  replay fails marks-only / certificate / end loads) or `pass`; the first `pass` is chosen;
* the chosen layout gets every per-order assertion of density4_random.replay (copied below);
* for seed 1 the same scan restricted to even steps is density4_random.search; its chosen (h, P)
  and ratio are recomputed from the cached classifications and asserted equal to the P6a table.

Rows run in parallel (multiprocessing); output is printed in row order, so the log is
deterministic. Per-row times go to stderr.

  python3 density4_seeds.py > density4_seeds.log            # all default rows
  python3 density4_seeds.py L table k seed                    # one row
"""
from collections import Counter
from math import isqrt
from multiprocessing import Pool
from pathlib import Path
import io
import statistics
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_random as d4
from density4_random import make_host, BlockRefiner, initial_loads, lex_ok, HH_GRID, P_FIRST, P_LAST
from density2_ties import wheel_cert_ok, end_stats, orders
from reach_fastrefine import thresholds, additive_quads
import census

N_STEPS = 2 * (P_LAST - P_FIRST) - 1          # j = 0..14: T*2^4 .. T*2^11


def grid(T):
    return [isqrt((T * T) << (8 + j)) for j in range(N_STEPS)]


def classify(level, table, k, hh, P, seed):
    H = make_host(level, table, k, hh, P, seed)
    ref = BlockRefiner(H, level, table)
    bad, mx = initial_loads(ref, H)
    if bad:
        return f"load:{len(bad)}", None
    res = ref.run("lex")
    ef, maxv, V = end_stats(res, level, table)
    if maxv < V and lex_ok(H, res):
        return "pass", (H, ref, mx)
    return f"lex(maxload={maxv})", None


def verify(level, table, k, H, ref, out, n_seeds=5):
    """density4_random.replay's assertions on every order; returns (t, M, ratio)."""
    T, V = thresholds(level, table)[3:]
    m = level ** 8
    M = max(H["host"])
    t = len(H["rows"])
    if len(H["host"]) <= d4.QUAD_CHECK_MAX:
        assert sorted(ref.quads) == sorted(additive_quads(ref.C))
    marks = H["marks"]
    comps = {frozenset(x) for x in H["rows"]} | {frozenset(pr) for pr in H["helpers"]}
    helper_of = {}
    for mk in marks:
        for pr in H["helpers"]:
            if pr[0] + pr[1] == mk[0] + mk[1]:
                helper_of[frozenset(pr)] = mk
    length_of = {}
    for b in range(k):
        for mk in marks:
            if H["kind"][mk[0]][1] == b:
                length_of[(b, mk[1] - mk[0])] = mk
    base = None
    for od in orders(n_seeds):
        res = ref.run(od)
        assert res["initial_el4"] == {tuple(pr) for pr in marks}
        assert all(r[0] == 4 for r in res["trace"]) and len(res["trace"]) == len(marks)
        assert {r[1] for r in res["trace"]} == set(marks)
        assert sorted(res["F"]) == sorted(H["target"])
        assert {frozenset(x) for x in census.components(res["U"], res["adj"])} == comps
        for e in res["E"]:
            a, b = sorted(e)
            tag = res["origin"][e]
            assert tag[0] == "4yes"
            if e in helper_of:
                assert tag[1] == helper_of[e]
            else:
                assert tag[1] == length_of[(H["kind"][a][1], b - a)]
        assert wheel_cert_ok(H["rows"], res["adj"])
        ef, maxv, V = end_stats(res, level, table)
        assert maxv < V and ef <= 24 * m * level ** 3
        key = (frozenset(res["E"]), frozenset(res["U"]), t, ef, maxv)
        base = base or key
        assert key == base
    print(f"  all {len(orders(n_seeds))} orders (lex, revlex, seed:1-{n_seeds}): marks-only queries, "
          f"wheel_cert_ok, |E|={len(base[0])} edge_free={base[3]} max_end_vertex_load={base[4]}<V={V}, "
          f"same final (E,U,t)", file=out)
    return t, M, t / (M * V) ** (1 / 3)


def row(args):
    level, table, k, seed = args
    t0 = time.time()
    out = io.StringIO()
    T = thresholds(level, table)[3]
    G = grid(T)
    print(f"seeds L={level} table={table} k={k} layout_seed={seed}", file=out)
    cache, chosen = {}, None
    for hh in HH_GRID:
        if hh >= T // 2 or chosen:
            break
        for j, P in enumerate(G):
            c, data = classify(level, table, k, hh, P, seed)
            cache[(hh, j)] = c
            print(f"  hh={hh} j={j} P={P}: {c}", file=out)
            if c == "pass":
                chosen = (hh, j, P, data)
                break
    if not chosen:
        print("  RESULT no layout on the grid", file=out)
        return out.getvalue(), dict(L=level, k=k, seed=seed, cache=cache, ratio=None), time.time() - t0
    hh, j, P, (H, ref, mx) = chosen
    print(f"  chosen: hh={hh} j={j} P={P} S={H['S']} R={H['R']} |U|={len(H['host'])} "
          f"initial_quads={len(ref.quads)}", file=out)
    print("  max initial loads: " + " ".join(f"{c.replace(' ', '_')}={v}" for c, v in sorted(mx.items()))
          + f" (<T={T}; marks =T)", file=out)
    t, M, ratio = verify(level, table, k, H, ref, out)
    print(f"  RESULT L={level} k={k} seed={seed}: hh={hh} P={P} t={t} M={M} t/(MV)^(1/3)={ratio:.4f}", file=out)
    info = dict(L=level, k=k, seed=seed, cache=cache, ratio=ratio, hh=hh, j=j, P=P)
    if seed == 1:      # density4_random's coarse search: even steps only, from the same classifications
        coarse = None
        for hh2 in HH_GRID:
            if hh2 >= T // 2 or coarse:
                break
            for j2 in range(0, N_STEPS, 2):
                if (hh2, j2) not in cache:
                    cache[(hh2, j2)], data2 = classify(level, table, k, hh2, G[j2], seed)
                    print(f"  (coarse) hh={hh2} j={j2} P={G[j2]}: {cache[(hh2, j2)]}", file=out)
                    if cache[(hh2, j2)] == "pass":
                        Hc = data2[0]
                        coarse = (hh2, G[j2], len(Hc["rows"]), max(Hc["host"]))
                        break
                elif cache[(hh2, j2)] == "pass":
                    Hc = make_host(level, table, k, hh2, G[j2], seed)
                    coarse = (hh2, G[j2], len(Hc["rows"]), max(Hc["host"]))
                    break
        V = thresholds(level, table)[4]
        cr = coarse[2] / (coarse[3] * V) ** (1 / 3)
        assert (coarse[0], coarse[1], coarse[2], coarse[3]) == P6A[(level, k)], (coarse, P6A[(level, k)])
        print(f"  coarse grid (density4_random.search): hh={coarse[0]} P={coarse[1]} t={coarse[2]} "
              f"M={coarse[3]} ratio={cr:.4f} = DENSITY4_RANDOM table", file=out)
        info["coarse_ratio"] = cr
    return out.getvalue(), info, time.time() - t0


P6A = {  # (L, k): (hh, P, t, M) from density4_random.log
    (6, 2): (3, 4608, 66, 18574243), (6, 4): (3, 9216, 132, 657487718),
    (8, 2): (3, 65536, 122, 167475006), (8, 4): (3, 32768, 244, 1806499592),
    (10, 2): (3, 51200, 194, 131923732), (10, 4): (3, 204800, 388, 10258329740),
}
LK = [(6, 2), (6, 4), (8, 2), (8, 4), (10, 2), (10, 4)]
SEEDS = range(1, 6)


def summary(infos):
    print("SUMMARY t/(MV)^(1/3) over layout seeds 1-5 (fine grid, factor sqrt 2)")
    for L, k in LK:
        rs = [i for i in infos if (i["L"], i["k"]) == (L, k)]
        ok = sorted(i["ratio"] for i in rs if i["ratio"] is not None)
        T = thresholds(L, "ordinary")[3]
        G = grid(T)
        print(f"  L={L} k={k}: passing seeds {len(ok)}/{len(rs)}  min={ok[0]:.4f} median={statistics.median(ok):.4f} "
              f"max={ok[-1]:.4f}  chosen P/T: {[i['P'] / T for i in sorted(rs, key=lambda i: i['seed'])]}")
        hh0 = HH_GRID[0]
        for j, P in enumerate(G):
            cs = [i["cache"].get((hh0, j)) for i in rs]
            tried = [c for c in cs if c is not None]
            if not tried:
                continue
            nfail = sum(c != "pass" for c in tried)
            nlex = sum(c.startswith("lex") for c in tried)
            print(f"    hh={hh0} P={P} (T*2^{4 + j / 2:g}): tried {len(tried)}, failed {nfail} "
                  f"(load {nfail - nlex}, lex {nlex}), passed {len(tried) - nfail}")


def final_probe(level=4, k=1, hh=3, seed=1, exps=(16, 17, 18)):
    """Final table, measured: per candidate P = 2^e the four-set count, build+load time, bad pairs,
    and, where the loads pass, why the lex replay fails (rule counts, wheel hubs removed)."""
    T1 = thresholds(level, "final")[0]
    T, V = thresholds(level, "final")[3:]
    print(f"final-table probe L={level} k={k} hh={hh} seed={seed}: T1={T1} T={T} V={V} w={T - hh}")
    for e in exps:
        P = 1 << e
        t0 = time.time()
        H = make_host(level, "final", k, hh, P, seed)
        ref = BlockRefiner(H, level, "final")
        bad, mx = initial_loads(ref, H)
        tb = time.time() - t0
        print(f"  P=2^{e}: |U|={len(H['host'])} four-sets={len(ref.quads)} bad_pairs={len(bad)} "
              f"max_loads={dict(sorted(mx.items()))}", flush=True)
        print(f"    build+loads {tb:.0f}s", file=sys.stderr, flush=True)
        if bad:
            continue
        t0 = time.time()
        res = ref.run("lex")
        ef, maxv, V = end_stats(res, level, "final")
        rules = Counter(r[0] for r in res["trace"])
        hubs = {r[5] for r in H["rows"]}
        rims = {v for r in H["rows"] for v in r[:5]}
        r1 = [r[1] for r in res["trace"] if r[0] == 1]
        q4 = {r[1] for r in res["trace"] if r[0] == 4}
        intact = sum(wheel_cert_ok([r], res["adj"]) for r in H["rows"])
        hub_alive = sum(r[5] in res["U"] for r in H["rows"])
        print(f"    lex: rule counts {dict(sorted(rules.items()))}; rule-4 queries = marks: {q4 == set(H['marks'])}; "
              f"rule-1 queries on hubs {sum(v in hubs for v in r1)}, on rims {sum(v in rims for v in r1)}, "
              f"other {sum(v not in hubs and v not in rims for v in r1)}; hubs alive {hub_alive}/{len(H['rows'])}; "
              f"wheels certified {intact}/{len(H['rows'])}; max end vertex load {maxv} (V={V}); edge_free={ef}",
              flush=True)
        print(f"    lex {time.time() - t0:.0f}s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a == ["final"]:
        final_probe()
    elif a:
        text, info, dt = row((int(a[0]), a[1], int(a[2]), int(a[3])))
        print(text, end="")
        print(f"time {dt:.0f}s", file=sys.stderr)
    else:
        jobs = [(L, "ordinary", k, s) for L, k in LK for s in SEEDS]
        infos = []
        with Pool(4) as pool:
            for (text, info, dt), jb in zip(pool.imap(row, jobs), jobs):
                print(text, end="", flush=True)
                print(f"{jb} time {dt:.0f}s", file=sys.stderr, flush=True)
                infos.append(info)
        summary(infos)
