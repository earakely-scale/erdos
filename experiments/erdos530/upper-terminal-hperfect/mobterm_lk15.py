"""MOBTERM_LK15: a graph H ⊇ G[X] on the k = 11 Möbius core with max degree 9 and every pair load < T4(10).
Run python3 -IB mobterm_lk15.py.

Imports mobterm, mobterm_lk, mobterm_lk3 and mobterm_lk8 unchanged.

Part S (search) rebuilds H with a degree-capped lazy greedy on the edge-free four-sets through the heavy pairs
(the pool of mobterm_lk8.edge_free_pool) and asserts the result equals mobterm_lk15_H.txt.
Part V (verification) does not use the search: it reads mobterm_lk15_H.txt, asserts G[X] ⊆ H and Δ(H) ≤ 9,
recomputes the H-edge-free four-set load of every heavy pair with mobterm_lk8.edge_free_pool (adjacency =
H), asserts every load is < T4 = 1600, and recounts a sample of loads with mobterm_lk3.edge_free_pair_load.
Pairs that are not heavy lie in fewer than T4 four-sets on X at all, so they need no check.
"""
import heapq
import resource
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
import numpy as np

import mobterm
import mobterm_lk
import mobterm_lk3
import mobterm_lk8

L = 10
CAP = 9
CAPS = (9, 6)   # T1(10) - 1, and the smallest cap at which the greedy below still succeeds


def h_file(cap):
    return HERE / ("mobterm_lk15_H.txt" if cap == CAP else f"mobterm_lk15_H_cap{cap}.txt")


def setup():
    sites, D, E = mobterm_lk8.core()
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    assert (T1, T4) == (10, 1600) and CAP == T1 - 1
    sums, diffs = mobterm_lk.site_counts(sites)
    cand_v = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)
    assert len(cand_v) == 5490
    return sites, D, E, T4, cand_v


def build_pool(sites, E, cand_v):
    n = len(sites)
    idx = {v: i for i, v in enumerate(sites)}
    cand = [(idx[a], idx[b]) for a, b in cand_v]
    pool, quads, through, pos, lo = mobterm_lk8.edge_free_pool(sites, E, cand)
    assert len(pool) == 6226269
    return cand, len(pool), quads.astype(np.int64)


def greedy(sites, E, T4, cand, npool, quads, cap):
    """Lazy greedy: repeatedly add the pair (both ends of degree < CAP) whose insertion lowers the total
    excess sum_p max(0, load(p) - T4 + 1) over heavy pairs p the most (score is an upper estimate that only
    decreases, recomputed on pop), until no heavy pair has load >= T4."""
    n = len(sites)
    idx = {v: i for i, v in enumerate(sites)}
    codes = np.stack([quads[:, x] * n + quads[:, y] for x in range(4) for y in range(x + 1, 4)], axis=1)
    pairs, inv = np.unique(codes, return_inverse=True)
    inv = inv.reshape(codes.shape)
    P, Q = len(pairs), len(quads)
    pi, pj = pairs // n, pairs % n
    cv = np.array([i * n + j for i, j in cand], dtype=np.int64)
    cc = np.minimum(np.searchsorted(pairs, cv), P - 1)
    hit = pairs[cc] == cv
    iscand = np.zeros(P, dtype=bool)
    iscand[cc[hit]] = True
    load = np.bincount(inv.ravel(), minlength=P).astype(np.int64)
    order = np.argsort(inv.ravel(), kind="stable")
    qof = order // 6
    start = np.r_[0, np.cumsum(load)]
    alive = np.ones(Q, dtype=bool)
    deg = np.zeros(n, dtype=np.int64)
    for e in E:
        for v in e:
            deg[idx[v]] += 1
    ov = iscand & (load >= T4)
    elig0, excess0 = int(ov.sum()), int((load[ov] - T4 + 1).sum())

    def score(e):
        qs = qof[start[e]:start[e + 1]]
        qs = qs[alive[qs]]
        s = int(ov[inv[qs]].sum())
        if ov[e]:
            s += int(load[e]) - T4 + 1 - len(qs)
        return s

    w = ov[inv].sum(1)
    sc = np.bincount(inv.ravel(), weights=np.repeat(w, 6), minlength=P).astype(np.int64)
    sc = sc - np.where(ov, load, 0) + np.where(ov, load - T4 + 1, 0)
    heap = [(-int(s), int(e)) for e, s in enumerate(sc) if s > 0]
    heapq.heapify(heap)
    added = set()
    S = []
    while ov.any():
        s, e = heapq.heappop(heap)
        s = -s
        if e in added or deg[pi[e]] >= cap or deg[pj[e]] >= cap:
            continue
        s2 = score(e)
        if s2 < s:
            if s2 > 0:
                heapq.heappush(heap, (-s2, e))
            continue
        added.add(e)
        S.append((sites[pi[e]], sites[pj[e]]))
        deg[pi[e]] += 1
        deg[pj[e]] += 1
        qs = qof[start[e]:start[e + 1]]
        qs = qs[alive[qs]]
        alive[qs] = False
        pp = inv[qs].ravel()
        np.subtract.at(load, pp, 1)
        ov[pp] = iscand[pp] & (load[pp] >= T4)
        ov[e] = False
    return S, dict(ncand_pool=int(hit.sum()), pool=npool, pairs=P, elig0=elig0, excess0=excess0)


def part_s(sites, E, T4, cand_v, cand, npool, quads, cap):
    S, info = greedy(sites, E, T4, cand, npool, quads, cap)
    txt = "".join(f"{a} {b}\n" for a, b in sorted(S))
    assert h_file(cap).read_text() == txt, f"search result differs from {h_file(cap).name}"
    print(f"Part S: pool of {info['pool']} G[X]-edge-free four-sets through the {len(cand_v)} heavy pairs "
          f"({info['ncand_pool']} of them non-edges of G[X] with positive load), {info['pairs']} pairs in "
          f"these four-sets; {info['elig0']} heavy pairs have load >= T4 after G[X] (total excess "
          f"{info['excess0']}); the degree-capped greedy (cap {cap}) adds {len(S)} edges and ends with no load "
          f">= T4; the result equals {h_file(cap).name}", flush=True)


def part_v(sites, D, E, T4, cand_v, cap):
    H_FILE = h_file(cap)
    X = set(sites)
    extra = [tuple(map(int, line.split())) for line in H_FILE.read_text().splitlines()]
    extra = [frozenset(p) for p in extra]
    assert all(len(p) == 2 and p <= X for p in extra) and len(set(extra)) == len(extra)
    assert not set(extra) & E
    H = E | set(extra)
    deg = Counter(v for e in H for v in e)
    assert max(deg.values()) <= cap
    idx = {v: i for i, v in enumerate(sites)}
    cand = [(idx[a], idx[b]) for a, b in cand_v]
    pool, quads, through, pos, lo = mobterm_lk8.edge_free_pool(sites, H, cand)
    load = np.array([len(t) for t in through], dtype=np.int64)
    assert int(load.max()) < T4
    step = len(cand_v) // 40
    for k in range(0, len(cand_v), step):
        a, b = cand_v[k]
        assert load[k] == mobterm_lk3.edge_free_pair_load(sites, H, a, b)
    heavy = {frozenset(p) for p in cand_v}
    n_heavy = sum(1 for p in extra if p in heavy)
    dd = Counter(abs(a - b) for a, b in (sorted(p) for p in extra))
    keys = Counter(bool(mobterm.relation(*sorted(p), 5, D)) for p in extra)
    print(f"Part V ({H_FILE.name}): H = G[X] + {len(extra)} edges ({len(H)} edges), max degree {max(deg.values())} <= {cap} "
          f"(degree histogram {sorted(Counter(deg[v] for v in sites).items())}); H-edge-free four-set loads "
          f"of all {len(cand_v)} heavy pairs recomputed: max {int(load.max())} < T4={T4} "
          f"({len(range(0, len(cand_v), step))} recounted with mobterm_lk3.edge_free_pair_load); "
          f"pairs that are not heavy lie in < T4 four-sets on X", flush=True)
    print(f"  extra edges: {n_heavy} are heavy pairs, {len(extra) - n_heavy} are not (initial load < T4, so "
          f"rule 4 can never query them); {keys[True]} carry a relation key (sum 0/5 or difference 1/D); "
          f"{len(dd)} distinct differences, top 6 (multiples of D={D}): "
          f"{[(d // D if d % D == 0 else d, c) for d, c in dd.most_common(6)]}", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    sites, D, E, T4, cand_v = setup()
    cand, npool, quads = build_pool(sites, E, cand_v)
    for cap in CAPS:
        part_s(sites, E, T4, cand_v, cand, npool, quads, cap)
    del quads
    for cap in CAPS:
        part_v(sites, D, E, T4, cand_v, cap)
    print(f"Answer (a): such an H exists, even with max degree {min(CAPS)}", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
