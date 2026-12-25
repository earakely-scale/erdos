"""MOBTERM_LK16 (Erdős #530, BOUND P9ba, t-27ff7b93b1): the L = 10 padded-host run of the k = 11 Mobius core,
followed past the rule-1 removal of site 13842 (MOBTERM_LK8 section 3 item 1) to termination.

Run: python3 -IB mobterm_lk16.py > mobterm_lk16.log (timing on stderr).

Part A  mobterm_lk6.part_a (refine's rule-1 / rule-4 branches, checked on its source) plus a check of remove():
        it deletes v from U, drops v's edges, and kills every live four-set through v.
Part C  mobterm_lk8.part_c(10): host checks at L = 10 (unchanged).
Part R  the vectorised replay of mobterm_lk8.replay, extended by rule 1: before every rule-4 step, while some
        site of X has degree >= T1 the least such site is removed (its edges are dropped, so neighbour degrees
        fall, and every pool four-set through it is killed, lowering the loads of the candidate pairs in it).
        Consistency with LK8: the first 387 No queries equal mobterm_lk8.replay's, query 387 is {13842, 17280},
        and the first removal is 13842 right after it.
Part W  survival of non-h-perfect witnesses: the MOBTERM_LK9 clean Lemma F witnesses (mobterm_lk9.lemma_f_witnesses,
        routed in G[X], certified by ep3.certify), recomputed against the final S, kept only if they avoid every
        removed site.  A kept witness W has no S edge inside and W is inside U, so the final graph induces on W
        exactly G[X][W], which is not h-perfect.
Imports are unchanged.
"""
import hashlib
import resource
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]
import inspect                  # noqa: E402

import numpy as np              # noqa: E402

import mobterm                  # noqa: E402
import mobterm_lk3              # noqa: E402
import mobterm_lk6              # noqa: E402
import mobterm_lk7 as lk7       # noqa: E402
import mobterm_lk8 as lk8       # noqa: E402
import mobterm_lk9 as lk9       # noqa: E402
import reach_fastrefine         # noqa: E402

assert __debug__, "run without -O"
L = 10


def part_a():
    mobterm_lk6.part_a()
    src = inspect.getsource(reach_fastrefine.refine)
    rem = ("    def remove(v):\n        U.discard(v)\n        for z in adj[v]:\n            adj[z].discard(v)\n"
           "            if len(adj[z]) < T1: el1.discard(z)\n        adj[v] = set()\n        el1.discard(v)\n")
    assert rem in src and "        for i in by_vert[v]:\n            if alive[i]: kill(i)\n" in src
    assert "if a == b or a not in U or b not in U or b in adj[a]:" in src
    print("Part A': remove(v) drops v from U and all its edges (neighbour degrees fall, so rule 1 never cascades "
          "from a removal) and kills every live four-set through v; add_edge ignores pairs with an end outside U")


def replay_full(sites, E):
    n = len(sites)
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    sums, diffs = lk8.mobterm_lk.site_counts(sites)
    cand_v = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)
    idx = {v: i for i, v in enumerate(sites)}
    cand = [(idx[a], idx[b]) for a, b in cand_v]
    pool, quads, through, pos, lo = lk8.edge_free_pool(sites, E, cand)
    load = np.array([len(t) for t in through], dtype=np.int64)
    cid = np.full(n * n, -1, dtype=np.int64)
    cid[[i * n + j for i, j in cand]] = np.arange(len(cand))
    qp = np.stack([cid[quads[:, x] * n + quads[:, y]] for x in range(4) for y in range(x + 1, 4)], axis=1)
    alive = np.ones(len(pool), dtype=bool)
    # by_vert on the pool
    flat = quads.ravel()
    order = np.argsort(flat, kind="stable")
    starts = np.searchsorted(flat[order], np.arange(n + 1))
    by_vert = [order[starts[v]:starts[v + 1]] // 4 for v in range(n)]
    adj = [set() for _ in range(n)]
    for e in E:
        a, b = (idx[v] for v in e)
        adj[a].add(b); adj[b].add(a)
    inU = np.ones(n, dtype=bool)
    events = []                       # ('no', a, b) or ('rm', v, degree, No-query count so far)

    def kill(ids):
        d = ids[alive[ids]]
        alive[d] = False
        p = qp[d].ravel()
        np.subtract.at(load, p[p >= 0], 1)

    nno = 0
    while True:
        bad = [v for v in range(n) if inU[v] and len(adj[v]) >= T1]
        if bad:
            v = min(bad)                                  # sites sorted, so index order = value order
            events.append(("rm", sites[v], len(adj[v]), nno))
            inU[v] = False
            for z in adj[v]:
                adj[z].discard(v)
            adj[v] = set()
            kill(by_vert[v])
            continue
        el = np.flatnonzero(load >= T4)
        if not len(el):
            break
        k = int(el[0])
        i, j = cand[k]
        assert inU[i] and inU[j] and j not in adj[i]      # a live four-set through P has P inside U, P a non-edge
        nno += 1
        events.append(("no", sites[i], sites[j], int(load[k])))
        adj[i].add(j); adj[j].add(i)
        kill(through[k])
        assert load[k] == 0
    U = [sites[v] for v in range(n) if inU[v]]
    Efin = {frozenset((sites[a], sites[b])) for a in range(n) for b in adj[a] if a < b}
    return events, U, Efin, dict(T1=T1, T4=T4, final_load=int(load[[inU[i] and inU[j] for i, j in cand]].max(initial=0)),
                                 ncand=len(cand), pool=len(pool))


def main():
    t0 = time.time()
    part_a()
    lk8.part_c(L)
    sites, D, E = lk8.core()
    S8, first_bad, _ = lk8.replay(sites, E, L)
    assert first_bad[0] == 387 and first_bad[1] == 13842 and S8[386] == (13842, 17280)
    print(f"   [{time.time() - t0:.0f} s] LK8 replay", file=sys.stderr, flush=True)
    events, U, Efin, info = replay_full(sites, E)
    print(f"   [{time.time() - t0:.0f} s] full replay", file=sys.stderr, flush=True)
    nos = [(a, b) for t, a, b, _ in events if t == "no"]
    rms = [(i, e) for i, e in enumerate(events) if e[0] == "rm"]
    assert nos[:387] == S8[:387] and events[387] == ("rm", 13842, 10, 387)
    assert all(e[0] == "no" for e in events[:387])
    T1, T4 = info["T1"], info["T4"]
    print(f"Part R: L={L}, T1={T1}, T4={T4}; {info['ncand']} candidate pairs, pool {info['pool']}. "
          f"Consistency with LK8: first 387 No queries identical to mobterm_lk8.replay, query 387 = (13842, 17280), "
          f"then rule 1 removes 13842 (degree 10).")
    print(f"  run terminates after {len(nos)} No queries and {len(rms)} rule-1 removals; "
          f"max live load of a candidate pair inside U at the end: {info['final_load']} < T4")
    print("  removal sequence (site, degree at removal, No queries before it):")
    for i, e in rms:
        print(f"    {e[1]} deg {e[2]} after {e[3]} No")
    removed = {e[1] for _, e in rms}
    assert len(removed) == len(rms) and set(U) == set(sites) - removed
    Sfin = [p for p in nos if p[0] in U and p[1] in U]
    deg = Counter(v for e in Efin for v in e)
    EX = {e for e in E if e <= set(U)}
    assert Efin == EX | {frozenset(p) for p in Sfin}
    assert max(deg.values()) < T1
    hS = hashlib.sha256("".join(f"{a} {b}\n" for a, b in nos).encode()).hexdigest()
    print(f"  final U∩X: {len(U)} of {len(sites)} sites; final graph on U∩X: {len(Efin)} edges "
          f"({len(EX)} of G[X], {len(Sfin)} 4no edges inside U, {len(nos) - len(Sfin)} 4no edges lost with a removed end); "
          f"max degree {max(deg.values())} < T1; degree histogram {sorted(Counter(deg[v] for v in U).items())}")
    print(f"  SHA-256 of the No-query sequence: {hS}")
    ds = Counter(abs(b - a) // D if abs(b - a) % D == 0 else abs(b - a) for a, b in nos)
    print(f"  differences of the No pairs (multiples of D={D}), top 6: {ds.most_common(6)}")
    print(f"   [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)

    # Part W
    _, _, _, _, paths, *_ = lk8.mobterm.ep2.embed_mobius(11, 11, 9, 5, 5, 30, 5)
    nb = defaultdict(set)
    for e in E:
        a, b = tuple(e)
        nb[a].add(b); nb[b].add(a)
    specs, LF, n_unclean, n_fail = lk9.lemma_f_witnesses(paths, nos, nb)
    alive_w = [(sp, W) for sp, W in LF if not (W & removed)]
    Fset = {frozenset(p) for p in Sfin}
    for sp, W in alive_w:
        assert W <= set(U) and not any(e <= W for e in Fset)
        assert {e for e in Efin if e <= W} == {e for e in E if e <= W}
    print(f"Part W: Lemma F witnesses (mobterm_lk9.lemma_f_witnesses against all {len(nos)} No edges): {len(specs)} "
          f"specs, {n_unclean} contain a No edge, {n_fail} not certified, {len(LF)} clean certified; "
          f"{len(alive_w)} of them avoid every removed site")
    if alive_w:
        sp, W = min(alive_w, key=lambda t: len(t[1]))
        print(f"  => the final graph on U∩X has a non-h-perfect induced subgraph (smallest surviving witness: spec {sp}, "
              f"{len(W)} vertices)   [exact computation]")
    else:
        print("  no Lemma F witness survives (each one meets a removed site or holds a No edge)")
    # Part W2: certified atoms of the final graph itself (mobterm_lk7 ball + certify_exact + shrink, as in LK9 B)
    nbF = defaultdict(set)
    for e in Efin:
        a, b = tuple(e)
        nbF[a].add(b); nbF[b].add(a)
    Sv = sorted({v for p in Sfin for v in p})
    atoms = {}
    for n_done, v in enumerate(Sv):
        if n_done % 50 == 0:
            print(f"   ball {n_done}/{len(Sv)}, atoms {len(atoms)} [{time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
        for r in (2, 3):
            B = lk7.ball(nbF, v, r)
            if len(B) > 40 or lk7.certify_exact(B, nbF) is None:
                continue
            A = frozenset(lk7.shrink(B, nbF))
            if A not in atoms:
                (wv, al), x = lk7.certify_exact(A, nbF)
                assert wv > al and A <= set(U)
                atoms[A] = (wv, al)
            break
    print(f"Part W2: balls of radius 2 and 3 (at most 40 vertices) in the final graph around the {len(Sv)} ends of "
          f"4no edges inside U: {len(atoms)} distinct certified atoms (census.check_point, w = 1, rational x, "
          f"w.x > alpha), each a minimal non-h-perfect induced subgraph found this way")
    for A in sorted(atoms, key=lambda A: (len(A), sorted(A)))[:10]:
        wv, al = atoms[A]
        print(f"    size {len(A)}: w.x = {wv} > alpha = {al}: {sorted(A)}")
    if atoms:
        print("  => the final graph on U∩X is not h-perfect   [exact computation]")
    else:
        print("  => no certified atom found; h-perfection of the final graph is not settled here   [open]")
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - t0:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
