"""MOBTERM_LK8: the padded host's rule-4 No phase at L = 10 for the k = 11 Mobius core.  Run python3 -IB mobterm_lk8.py.

Imports mobterm, mobterm_lk, mobterm_lk2, mobterm_lk3, mobterm_lk4, mobterm_lk6 and reach_fastrefine unchanged.

Part A is mobterm_lk6.part_a (facts about refine's rule-1 / rule-4 branches, checked on its source).
Part R is MOBTERM_LK6 Part B's replay, vectorised with numpy so that it runs at L = 10 (5,490 candidate
pairs instead of 395).  It is validated twice: at L = 11 it must reproduce mobterm_lk6_S_L11.txt exactly
(SHA-256 below), and at L = 10 the candidate set is mobterm_lk3.heavy_pairs and a sample of initial loads is
recounted with mobterm_lk3.edge_free_pair_load.
Part C builds the padded host at L = 10 and reruns MOBTERM_LK6 Part C's host checks there.
"""
import hashlib
import resource
import sys
import time
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))   # python3 -I leaves the script folder off sys.path
import numpy as np

import mobterm
import mobterm_lk
import mobterm_lk2
import mobterm_lk3
import mobterm_lk4
import mobterm_lk6

K = 11
SHA_S11 = "8c569961fe2db85589b4abc69efa2efc89bdb697f43dce506d8e6f66637dd0bd"


def core():
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = lengths[1]
    assert len(sites) == 2473 and sums_used == [0, 5] and D == 191
    sites = sorted(sites)
    E = mobterm_lk4.induced_edges(sites, 5, D)
    assert len(E) == 2583
    return sites, D, E


def edge_free_pool(sites, E, cand):
    """For each candidate pair (index i<j into sorted sites), the edge-free additive four-sets on X through
    it, as rows of a global pool of sorted index 4-tuples."""
    n = len(sites)
    S = np.asarray(sites, dtype=np.int64)
    lo = int(S.min())
    pos = np.full(int(S.max()) - lo + 1, -1, dtype=np.int64)
    pos[S - lo] = np.arange(n)
    adj = np.zeros((n, n), dtype=bool)
    for e in E:
        a, b = (int(pos[v - lo]) for v in e)
        adj[a, b] = adj[b, a] = True
    keys, owner = [], []
    ar = np.arange(n)
    for k, (i, j) in enumerate(cand):
        a, b = int(S[i]), int(S[j])
        parts = []
        for d in (a + b - S, S + (b - a), S - (b - a)):
            ok = (d >= lo) & (d - lo < len(pos))
            dd = np.where(ok, d - lo, 0)
            di = np.where(ok, pos[dd], -1)
            m = (di >= 0) & (ar != i) & (ar != j) & (di != i) & (di != j) & (di != ar)
            parts.append(np.stack([np.full(m.sum(), i), np.full(m.sum(), j), ar[m], di[m]], axis=1))
        q = np.sort(np.concatenate(parts), axis=1)
        free = np.ones(len(q), dtype=bool)
        for x in range(4):
            for y in range(x + 1, 4):
                free &= ~adj[q[:, x], q[:, y]]
        q = q[free]
        key = np.unique((q[:, 0] << 36) | (q[:, 1] << 24) | (q[:, 2] << 12) | q[:, 3])
        keys.append(key)
        owner.append(np.full(len(key), k, dtype=np.int64))
    allk = np.concatenate(keys)
    pool, inv = np.unique(allk, return_inverse=True)
    own = np.concatenate(owner)
    order = np.argsort(own, kind="stable")
    starts = np.r_[0, np.cumsum([len(x) for x in keys])]
    through = [inv[order[starts[k]:starts[k + 1]]] for k in range(len(cand))]
    quads = np.stack([(pool >> s) & 0xFFF for s in (36, 24, 12, 0)], axis=1)
    return pool, quads, through, pos, lo


def replay(sites, E, L, sample_check=0):
    n = len(sites)
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    sums, diffs = mobterm_lk.site_counts(sites)
    cand_v = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)       # site values, sorted
    idx = {v: i for i, v in enumerate(sites)}
    cand = [(idx[a], idx[b]) for a, b in cand_v]
    assert cand == sorted(cand)
    pool, quads, through, pos, lo = edge_free_pool(sites, E, cand)
    load = np.array([len(t) for t in through], dtype=np.int64)
    for k in range(0, len(cand), max(1, len(cand) // sample_check)) if sample_check else ():
        a, b = cand_v[k]
        assert load[k] == mobterm_lk3.edge_free_pair_load(sites, E, a, b)
    cid = np.full(n * n, -1, dtype=np.int64)
    cid[[i * n + j for i, j in cand]] = np.arange(len(cand))
    qp = np.stack([cid[quads[:, x] * n + quads[:, y]] for x in range(4) for y in range(x + 1, 4)], axis=1)
    alive = np.ones(len(pool), dtype=bool)
    eligible0 = int((load >= T4).sum())
    e0 = np.flatnonzero(load >= T4)
    pool_el = int(len(np.unique(np.concatenate([through[k] for k in e0])))) if len(e0) else 0
    excess0 = int(load.max()) - T4
    deg = np.zeros(n, dtype=np.int64)
    for e in E:
        for v in e:
            deg[idx[v]] += 1
    S, first_bad = [], None
    while True:
        el = np.flatnonzero(load >= T4)
        if not len(el):
            break
        k = int(el[0])
        i, j = cand[k]
        S.append((sites[i], sites[j]))
        for v in (i, j):
            deg[v] += 1
            if deg[v] >= T1 and first_bad is None:
                first_bad = (len(S), sites[v], S[-1], int(load[k]))
        t = through[k]
        dead = t[alive[t]]
        alive[dead] = False
        p = qp[dead].ravel()
        np.subtract.at(load, p[p >= 0], 1)
        assert load[k] == 0
    info = dict(T1=T1, T4=T4, T5=T5, ncand=len(cand), pool=len(pool), eligible0=eligible0, excess0=excess0, pool_el=pool_el,
                cand_v=cand_v, maxdeg=int(deg.max()), nbad=int((deg >= T1).sum()), final_load=int(load.max()))
    return S, first_bad, info


def part_r11(sites, E):
    S, first_bad, info = replay(sites, E, 11)
    txt = "".join(f"{a} {b}\n" for a, b in S)
    assert hashlib.sha256(txt.encode()).hexdigest() == SHA_S11 and len(S) == 187 and first_bad is None
    print(f"Part R (validation): the vectorised replay at L=11 reproduces mobterm_lk6_S_L11.txt "
          f"(187 No queries, SHA-256 {SHA_S11[:8]}...), pool {info['pool']}", flush=True)


def part_r10(sites, E, D):
    L = 10
    S, first_bad, info = replay(sites, E, L, sample_check=40)
    T1, T4 = info["T1"], info["T4"]
    assert (T1, T4) == (10, 1600)
    print(f"Part R: L={L}, T1={T1}, T4={T4}: {info['ncand']} candidate pairs (pairs in >= T4 four-sets on X), "
          f"pool {info['pool']} edge-free four-sets through them; {info['eligible0']} eligible after the four "
          f"Yes queries (largest load - T4 = {info['excess0']}; {info['pool_el']} pool four-sets through an "
          f"eligible pair); 41 initial loads recounted with "
          f"mobterm_lk3.edge_free_pair_load", flush=True)
    H = E | {frozenset(p) for p in S}
    assert len(H) == len(E) + len(S)
    ds = Counter(abs(b - a) for a, b in S)
    print(f"  rule-4 replay with rule 1 ignored: {len(S)} No queries, then no pair eligible "
          f"(max live load {info['final_load']} < T4); max degree in G[X]+S {info['maxdeg']} (T1={T1}); "
          f"{info['nbad']} sites of degree >= T1", flush=True)
    print(f"  differences of S (top 6, in multiples of D={D}): "
          f"{[(d // D if d % D == 0 else d, c) for d, c in ds.most_common(6)]}", flush=True)
    return S, first_bad, info


def part_c(L):
    """MOBTERM_LK6 Part C's host checks at level L (the padded host of MOBTERM_LK §1)."""
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = lengths[1]
    sums, diffs = mobterm_lk.site_counts(sites)
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    B, indices, Hb = mobterm_lk3.host_indices(sites, D, sums, diffs, L)
    A = L ** 16 // 12
    assert 4 * Hb < A
    mobterm_lk.check_band(indices)
    C, I, rec, pads, cls, shift, dummy = mobterm_lk.separated_host(sites, D, L, B, indices)
    expected = {frozenset(pair): key for key in rec for pair in cls[key] + pads[key]}
    assert all(len(cls[key]) + len(pads[key]) == T4 for key in rec)
    assert all(mobterm.relation(*edge, 5, D) == [key] for edge, key in expected.items())
    X = set(sites)
    assert X.isdisjoint(I) and len(I) == 8
    mobterm_lk.check_pad_quads(sorted(set(C) - set(I)), sums, cls, pads)
    mobterm_lk.check_queries(C, I, rec, expected, T4)
    pad_vertices = [v for e in expected if not e <= X for v in e]
    assert len(pad_vertices) == len(set(pad_vertices)) == 2 * len(indices) and set(pad_vertices).isdisjoint(X)
    assert set(C) - set(I) == X | set(pad_vertices) | {dummy}
    on_x = {e for e in expected if e <= X}
    assert on_x == mobterm_lk4.induced_edges(sorted(sites), 5, D)
    vload = mobterm_lk2.exact_vertex_loads(sites, sums)
    assert vload < T5
    print(f"Part C: padded host at L={L}: {len(indices)} pad pairs, |C|={len(C)}, 4H={4 * Hb} < A={A}; "
          f"every four-set touching a pad contains a designated edge; four Yes queries in lexicographic order, "
          f"each inserting its class of {T4} edges, whose edges on X are exactly G[X]; X is disjoint from I; "
          f"max four-sets on X through a site {vload} < T5={T5}", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    mobterm_lk6.part_a()
    sites, D, E = core()
    part_c(10)
    part_r11(sites, E)
    S, first_bad, info = part_r10(sites, E, D)
    assert first_bad is not None
    n, v, P, ld = first_bad
    i = S.index(P)
    assert i == n - 1
    deg = Counter(x for e in E for x in e) + Counter(x for p in S[:n] for x in p)
    assert v in P and deg[v] == info["T1"] and all(deg[x] < info["T1"] for x in deg if x != v)
    prior = [p for p in S[:n] if v in p]
    print(f"Answer (b): rule 1 becomes eligible at No query {n} of the replay, P={P} (its live load was {ld} >= "
          f"T4): site {v} reaches degree {deg[v]} = T1 (G[X]-degree {Counter(x for e in E for x in e)[v]}, "
          f"{len(prior)} 4no edges: {prior}).", flush=True)
    print(f"  refine tests rule 1 before rule 4 and v is not in I, so v is removed before query {n + 1}: "
          f"X is not inside U for this host at L=10", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
