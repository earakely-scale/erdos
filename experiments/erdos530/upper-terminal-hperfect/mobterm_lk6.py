"""MOBTERM_LK6: rule-4 No edges on X for the k = 11 Mobius core at L = 11.  Run python3 -IB mobterm_lk6.py.

Imports mobterm, mobterm_lk, mobterm_lk3, mobterm_lk4 and reach_fastrefine unchanged.

Part A (exact, on the source of reach_fastrefine.refine): a rule-4 query at a pair P not inside I adds the
edge P with tag '4no' and nothing else; such edges are exempt from the (T5) origin check; rule 1 (degree >= T1)
is tested before rule 4.

Part B (exact, on X = ep2.embed_mobius(11,11,9,5,5,30,5)): the rule-4 phase is replayed on X.  Only the
395 pairs in >= T4(11) four-sets on X can ever be eligible.  Starting from the edge-free four-sets on X
(the active four-sets after the four Yes queries of the padded host, MOBTERM_LK3 §2), the lexicographically
least eligible pair gets a No (X is disjoint from I), its edge is added and every four-set through it dies.
The replay records the added edges S, the degrees in H = G[X] + S, and checks (i) for H independently with
mobterm_lk3.edge_free_pair_load.
"""
import inspect
import resource
import sys
import time
from collections import Counter
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))   # python3 -I leaves the script folder off sys.path
import mobterm
import mobterm_lk
import mobterm_lk2
import mobterm_lk3
import mobterm_lk4
import reach_fastrefine

K = 11
L = 11


def part_a():
    src = inspect.getsource(reach_fastrefine.refine)
    # the rule-4 branch, verbatim
    branch = ("        if el4:\n"
              "            while s4[i4] not in el4: i4 += 1\n"
              "            P = s4[i4]\n"
              "            if set(P) <= I:\n")
    assert branch in src
    assert "            else:\n                add_edge(*P, tag='4no')\n            continue\n        if el5:" in src
    assert "if tag not in ('2no', '4no'):" in src            # (T5) is not checked on 4no edges
    assert src.index("        if el1:") < src.index("        if el4:")
    assert "if len(adj[z]) >= T1: el1.add(z)" in src
    assert "            else:\n                remove(v)\n            continue\n        if el2:" in src
    print("Part A: a rule-4 No at P (P not inside I) adds exactly the edge P, tagged 4no and exempt from (T5); "
          "rule 1 is tested first and removes a vertex outside I of degree >= T1", flush=True)


def part_b():
    *_, sites, sums_used, lengths, _ = mobterm.ep2.embed_mobius(K, K, 9, 5, 5, 30, 5)
    D = lengths[1]
    assert len(sites) == 2473 and sums_used == [0, 5] and D == 191
    X = set(sites)
    E = mobterm_lk4.induced_edges(sites, 5, D)
    assert E == {frozenset((a, b)) for a in X for b in X if a < b and mobterm.relation(a, b, 5, D)}
    assert len(E) == 2583
    T1, T2, T3, T4, T5 = mobterm.thresholds(L, "final")
    assert (T1, T4) == (11, 1936)
    sums, diffs = mobterm_lk.site_counts(sites)
    cand = mobterm_lk3.heavy_pairs(sites, sums, diffs, T4)
    assert len(cand) == 395
    # pool of edge-free four-sets through candidate pairs
    qid, qs, through = {}, [], {}
    for a, b in cand:
        ids = []
        for q in mobterm_lk4.quads_through(sites, a, b):
            if mobterm_lk4.has_edge(tuple(sorted(q)), E):
                continue
            if q not in qid:
                qid[q] = len(qs)
                qs.append(q)
            ids.append(qid[q])
        through[(a, b)] = ids
        assert len(ids) == mobterm_lk3.edge_free_pair_load(sites, E, a, b)
    alive = [True] * len(qs)
    load = {p: len(ids) for p, ids in through.items()}
    eligible0 = sorted(p for p in cand if load[p] >= T4)
    assert len(eligible0) == 347
    in_q = [[] for _ in qs]
    for p, ids in through.items():
        for i in ids:
            in_q[i].append(p)
    deg = Counter()
    for e in E:
        for v in e:
            deg[v] += 1
    assert max(deg.values()) == 4
    S = []
    first_bad = None
    while True:
        el = [p for p in cand if load[p] >= T4]
        if not el:
            break
        P = min(el)
        S.append(P)
        for v in P:
            deg[v] += 1
            if deg[v] >= T1 and first_bad is None:
                first_bad = (len(S), v, P)
        for i in through[P]:
            if alive[i]:
                alive[i] = False
                for p in in_q[i]:
                    load[p] -= 1
        assert load[P] == 0
    H = E | {frozenset(p) for p in S}
    assert len(H) == len(E) + len(S)                      # every 4no edge is new (it was edge-free before)
    sdeg = Counter(v for p in S for v in p)
    hdeg = Counter(v for e in H for v in e)
    # (i) for H, recounted independently; pairs outside cand are in < T4 four-sets on X in total
    worst = max(mobterm_lk3.edge_free_pair_load(sites, H, a, b) for a, b in cand)
    assert worst < T4
    ds = Counter(abs(b - a) for a, b in S)
    ss = Counter(a + b for a, b in S)
    print(f"Part B: L={L}, T1={T1}, T4={T4}: {len(cand)} candidate pairs, pool {len(qs)} edge-free four-sets; "
          f"{len(eligible0)} eligible at the start", flush=True)
    print(f"  rule-4 replay on X: {len(S)} No queries, all at pairs eligible when queried; then no pair of X is "
          f"eligible (H = G[X] + S: max H-edge-free four-sets through a pair {worst} < T4)", flush=True)
    print(f"  first query {S[0]}, last {S[-1]}; {len(S) - len(set(S))} repeats", flush=True)
    print(f"  4no edges per vertex: max {max(sdeg.values())}, {len(sdeg)} vertices touched; "
          f"degree in H: max {max(hdeg.values())} (T1={T1}); vertices of H-degree >= T1: "
          f"{sum(1 for v in hdeg if hdeg[v] >= T1)}", flush=True)
    print(f"  differences of S (top 6): {ds.most_common(6)}; sums of S (top 3): {ss.most_common(3)}", flush=True)
    top = Counter(sdeg).most_common(3)
    print(f"  most 4no edges at {top}", flush=True)
    if first_bad is None:
        print("  rule 1 never becomes eligible on X during the replay", flush=True)
    else:
        n, v, P = first_bad
        print(f"  rule 1 becomes eligible at query {n} ({P}): site {v} reaches degree {T1}; v is not in I, so "
              f"rule 1 removes it before the next rule-4 query and X is not inside U", flush=True)
    with open("mobterm_lk6_S_L11.txt", "w") as fh:
        fh.write("".join(f"{a} {b}\n" for a, b in S))
    return S, first_bad


def part_c(S):
    """The padded host of MOBTERM_LK §1 built at L = 11 (as MOBTERM_LK3 does at L = 12), and its checks."""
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
    vload = mobterm_lk2.exact_vertex_loads(sites, sums)
    assert vload < T5
    print(f"Part C: padded host at L={L}: {len(indices)} pad pairs, |C|={len(C)}, 4H={4 * Hb} < A={A}; "
          f"every four-set touching a pad contains a designated edge; four Yes queries in lexicographic "
          f"order, each inserting its class of {T4} edges; X is disjoint from I; max four-sets on X through "
          f"a site {vload} < T5={T5}", flush=True)
    on_x = {e for e in expected if e <= X}
    Hx = on_x | {frozenset(p) for p in S}
    NU = len(C) - len(I)
    J = 12 * L ** 2
    sne, dne = mobterm_lk3.nonedge_counts(sites, Hx)
    (d1, t1), (d2, t2), (d3, t3) = dne.most_common(3)
    print(f"  terminal graph on X is H (|H|={len(Hx)}); N_U={NU} <= 130L^2={130 * L ** 2}: {NU <= 130 * L ** 2}; "
          f"J=12L^2={J}; max nonedge sum multiplicity {max(sne.values())}; nonedge difference multiplicities "
          f"{t1} at d={d1}, {t2} at d={d2}, {t3} at d={d3}", flush=True)
    over = sorted(d for d, c in dne.items() if c + 1 > J)
    rows = []
    for d in over:
        npairs, msize = mobterm_lk3.seed_loss_matching(sites, Hx, d)
        rows.append((d, npairs, msize, npairs - (msize + 1) // 2))
    print(f"  differences with nonedge multiplicity + 1 > J, with the MOBTERM_LK3 §2 matching bound in H "
          f"(d, pairs, matching, seed bound): {rows}", flush=True)
    ok = all(r[3] + 1 <= J for r in rows)
    Q4 = 24 * L ** 11
    assert 2 * T4 <= NU <= 130 * L ** 2 and NU <= 24 * L ** 8 and 8 * L <= 12 * (NU + 8)
    assert NU * T5 <= 4 * Q4 and NU ** 4 <= 1040 ** 2 * L ** 25 and comb(NU, 2) <= 4 * Q4
    assert NU ** 2 <= 96 * 24 ** 3 * L ** 14
    assert 2 * max(max(sums.values()), 4) + 3 <= J and 2 * max(max(sne.values()), 4) + 3 <= J
    print(f"  the other (T0)-(T4) inequalities of MOBTERM_LK3 §2 hold at L={L} (asserted); all-pairs sum "
          f"multiplicity {max(sums.values())}", flush=True)
    adj = {v: set() for v in X}
    for e in Hx:
        a, b = tuple(e)
        adj[a].add(b); adj[b].add(a)
    tri_old = sum(1 for e in on_x for a, b in [tuple(e)] for c in adj[a] & adj[b]
                  if frozenset((a, c)) in on_x and frozenset((b, c)) in on_x) // 3
    tri_new = sum(1 for e in Hx for a, b in [tuple(e)] for c in adj[a] & adj[b]) // 3
    print(f"  triangles: {tri_old} in G[X], {tri_new} in H", flush=True)
    print(f"  (T3) seed bound <= J at every such difference: {ok}", flush=True)
    return ok


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    part_a()
    S, first_bad = part_b()
    assert first_bad is None
    part_c(S)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
