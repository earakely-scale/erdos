"""Block-layout inequality of DENSITY3.md, checked exactly on the accepted wheel hosts (Erdős #530).

For a host split into blocks (DENSITY: one block per copy; DENSITY2 and DENSITY2_TIES: one block per
pool), the final lexicographic refinement is replayed (density2_ties.Refiner, imported unchanged) and
the following are computed on the live set U and edge set E:

  r_j(δ)  number of nonedge pairs of U inside block j at difference δ > 0, R(δ) = Σ_j r_j(δ),
  N       Σ_δ R(δ),  S2 = Σ_δ R(δ)^2,
  Qa      alive four-sets (live and edge-free), Qd dead four-sets of U (some pair is an edge),
  Wmax    the largest difference between two live sites of one block.

It asserts:
  (1) every four-set of U meeting two blocks has two sites in each of two blocks, and it is alive
      exactly when its two within-block pairs are nonedges;
  (2) the inequality S2 <= 3N + 4Qa + 4Qd of the note, and Qd <= |E| * (largest initial edge load);
  (3) 4Qa = Σ_v (end vertex load) < n V;
  (4) every live pair has alive load < T (rule 4 is ineligible), so a within-block nonedge pair has
      at most T - 1 alive cross four-sets: R(δ) - r_i(δ) <= T - 1.
and prints which branch of the note's dichotomy the host is in (N <= 6 Wmax or not).
No existing script or log changes. Default run writes density3_check.log (stdout).
"""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
from reach_fastrefine import thresholds
import density
import density2
import density2_ties
from density2_ties import Refiner


def density_blocks(pools, copies, with_helpers=False, order=6):
    """density.make_host with its block index: (v - 1) // radix, recomputed from make_host's formulas."""
    host, target, marks, helpers, rows = density.make_host(pools, copies, with_helpers, order)
    offsets = tuple(2**i - 1 for i in range(order))
    gap = 2 * offsets[-1] + 1
    block_width = 2 * gap + offsets[-1] if with_helpers else offsets[-1]
    scales = [block_width * (pools - 1) + 1 + j for j in range(pools)]
    radix = 2 * block_width * scales[-1] + 1
    block = {v: (v - 1) // radix for v in host}
    for unit in marks + helpers + rows:                  # every placed unit lies in one block
        assert len({block[v] for v in unit}) == 1
    for v in host:
        assert (v - 1) % radix <= block_width * scales[-1]
    return host, target, block


def host_density(level, table, pools, with_helpers):
    T = thresholds(level, table)[3]
    copies = T - 1 if with_helpers else T
    return density_blocks(pools, copies, with_helpers)


def host_density2(level, table, g, pools):
    h = 4 * (g - 1)
    H = density2.make_host(level, table, g, h, pools)
    return H["host"], H["target"], {v: H["position"][v][0] for v in H["host"]}


def host_ties(level, table, g, pools):
    H = density2_ties.make_helper_host(level, table, g, pools)
    return H["host"], H["target"], {v: H["kind"][v][1] for v in H["host"]}


def check(name, level, table, host, target, block):
    t0 = time.time()
    T1, T2, T3, T4, T5 = thresholds(level, table)
    ref = Refiner(host, target, level, table)
    res = ref.run("lex")
    assert all(k == 4 for k, _ in res["trace"]), "only rule-4 queries in these hosts"
    U, E = res["U"], res["E"]
    n = len(U)
    alive = set(res["live_quads"])
    Qa = len(alive)
    inU = [q for q in ref.quads if all(v in U for v in q)]
    Qd = len(inU) - Qa
    assert alive <= set(inU)
    # (1) cross-block four-sets of U: two sites in each of two blocks, and alive
    cross = 0
    for q in inU:
        bs = Counter(block[v] for v in q)
        if len(bs) > 1:
            assert sorted(bs.values()) == [2, 2], (name, q)
            i, j = bs
            pi = frozenset(v for v in q if block[v] == i)
            pj = frozenset(v for v in q if block[v] == j)
            if pi not in E and pj not in E:      # only the two within-block pairs can be edges
                assert q in alive, (name, q)
                cross += 1
            else:
                assert q not in alive
    # (2) the inequality
    byb = {}
    for v in U:
        byb.setdefault(block[v], []).append(v)
    Rd = Counter()
    Wmax = 0
    for vs in byb.values():
        vs.sort()
        Wmax = max(Wmax, vs[-1] - vs[0])
        for a, b in combinations(vs, 2):
            if frozenset((a, b)) not in E:
                Rd[b - a] += 1
    N = sum(Rd.values())
    S2 = sum(x * x for x in Rd.values())
    edge_load = max((len(ref.by_pair.get(tuple(sorted(e)), ())) for e in E), default=0)
    assert Qd <= len(E) * edge_load
    rhs = 3 * N + 4 * Qa + 4 * Qd
    assert S2 <= rhs, (name, S2, rhs)
    # cross part: Σ_{i≠j} Σ_δ r_i r_j = 2 * (cross four-sets)
    per_block = {}
    for j, vs in byb.items():
        c = Counter()
        for a, b in combinations(vs, 2):
            if frozenset((a, b)) not in E:
                c[b - a] += 1
        per_block[j] = c
    within = sum(sum(x * x for x in c.values()) for c in per_block.values())
    # (4) terminal: every live pair has alive load < T4; for a within-block nonedge pair the alive
    #     cross four-sets number R(δ) - r_i(δ), so R(δ) <= T4 - 1 + max_i r_i(δ)  (part (B) of the note)
    pload = Counter()
    for q in alive:
        for p in combinations(q, 2):
            pload[p] += 1
    assert max(pload.values(), default=0) < T4
    cross_max = max((Rd[d] - c[d] for c in per_block.values() for d in c), default=0)
    assert cross_max <= T4 - 1
    assert S2 - within == 2 * cross, (name, S2 - within, cross)
    # (3) end vertex loads
    vload = Counter(v for q in alive for v in q)
    assert sum(vload.values()) == 4 * Qa and max(vload.values(), default=0) < T5
    b = len(byb)
    M = max(host)
    branch = "near-Sidon (N <= 6 Wmax)" if N <= 6 * Wmax else "dense (N > 6 Wmax)"
    print(f"| {name} | {level} | {table} | {b} | {n} | {len(E)} | {M:,} | {Wmax:,} | {N:,} | {S2:,} | "
          f"{Qa:,} | {Qd:,} | {cross:,} | {rhs:,} | {cross_max} / {T4 - 1} | {N / Wmax:.3f} | {branch} |",
          flush=True)
    print(f"{name} L={level} {table}: {time.time() - t0:.0f} s", file=sys.stderr, flush=True)


ROWS = [  # (name, level, table, builder, args)
    ("DENSITY", 6, "ordinary", host_density, (1, False)),
    ("DENSITY", 6, "ordinary", host_density, (2, False)),
    ("DENSITY", 6, "final", host_density, (1, False)),
    ("DENSITY helpers", 6, "ordinary", host_density, (1, True)),
    ("DENSITY2", 6, "ordinary", host_density2, (2, 1)),
    ("DENSITY2", 8, "ordinary", host_density2, (2, 1)),
    ("DENSITY2", 8, "ordinary", host_density2, (2, 2)),
    ("DENSITY2", 6, "final", host_density2, (4, 1)),
    ("DENSITY2_TIES", 6, "ordinary", host_ties, (2, 1)),
    ("DENSITY2_TIES", 8, "ordinary", host_ties, (2, 2)),
    ("DENSITY2_TIES", 6, "final", host_ties, (4, 1)),
]

if __name__ == "__main__":
    only = set(sys.argv[1:])
    print("| host | L | table | blocks b | live n | edges | max site M | Wmax | N | S2 | Qa | Qd | "
          "alive cross four-sets | 3N+4Qa+4Qd | max cross partners / T-1 | N/Wmax | branch |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for i, (name, level, table, build, args) in enumerate(ROWS):
        if only and str(i) not in only:
            continue
        host, target, block = build(level, table, *args)
        check(name, level, table, host, target, block)
    print("All rows satisfy (1)-(4).")
