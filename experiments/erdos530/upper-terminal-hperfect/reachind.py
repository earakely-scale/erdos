"""REACHIND (Erdos #530, BOUND P5e, t-cd79c89aad): INDUCED_TERM's F(a,b) hosts through the preceding
ordinary stage, as REACHMOB does for MOBTERM's Moebius hosts.

Two stages, same integer coordinates in [1, M], same Sidon target I in both calls: the ordinary five-rule table
at ell = ceil(m^(1/4)), then a fresh run of the final table at L = ceil(m^(1/8)) on the union F1 u U1 that the
first run returns (m = sqrt M).  Rows:
  published  M = 7^16, (ell, L) = (49, 7): INDUCED_TERM's own final-table host (induced_term.build, T4 = 784);
             the ordinary stage stops on its first eligibility test.
  active     M = 26^8, (ell, L) = (26, 6): the same placement, recorded pairs at scale M // 12 and pads raised to
             the ordinary T4 = 676 (single-label pairs only, as in INDUCED_TERM section 1); centres 149 (h + e_j)
             as in reachmob.active_layout; both stages answer one rule-4 "Yes" per label.
For every stage we assert: query count and order, F = I (or empty), nothing removed, the edge set equals
G[X] u pad K2s with G[X] = F(a,b) (cover.family via induced.family), every edge tagged 4yes by a recorded pair
whose label it carries, G[X] is one component on the prescribed sites, pads degree 1, dummy degree 0; and
terminality re-checked from scratch on the output (Delta < T1, no triple, edge-free four-set loads < T4, T5),
(T0), (T2), and REACHMOB's (T3) nonedge multiplicity budget.

Run (from this directory):  python3 -B reachind.py > reachind.log
Reuses reach_fastrefine.refine (unchanged), induced_term.build / rels / rows, reachmob.nonedge_peak and
mobterm.sidon_et; nothing copied.  Deterministic; timings on stderr only.
"""
import sys
import time
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reach_fastrefine import refine, thresholds, additive_quads
from mobterm import sidon_et
from induced import family
from reachmob import nonedge_peak
import induced_term as it


def active_layout(X, labels, T4, M, spacing=149):
    """induced_term.build with recorded pairs at A0 = M // 12, the dummy at M and pad centres
    spacing * (h + e_j) (Erdos-Turan indices e_j, h = max e_j), as in reachmob.active_layout."""
    Xs = set(X)
    assert spacing > max(c[1] for c in labels)      # pad sites of different labels never coincide
    A0 = M // 12
    cls = {c: [(u, v) for u, v in combinations(X, 2) if c in it.rels(u, v, labels)] for c in labels}
    single = {c: sum(len(it.rels(u, v, labels)) == 1 for u, v in cls[c]) for c in labels}
    need = {c: max(0, T4 - single[c]) for c in labels}
    e = sidon_et(sum(need.values()))
    h = e[-1]
    centres = iter(spacing * (h + x) for x in e)
    pads = {}
    for c in labels:
        pads[c] = []
        for _ in range(need[c]):
            t = next(centres)
            pads[c].append((c[1] - t, t) if c[0] == "R" else (t, t + c[1]))
    assert next(centres, None) is None
    rec = {}
    for i, c in enumerate(labels, 1):
        f = -i * A0 - 7 ** i
        rec[c] = (f, -f + c[1]) if c[0] == "R" else (f, f + c[1])
    I = sorted(v for pr in rec.values() for v in pr)
    sums = [a + b for a, b in combinations_with_replacement(I, 2)]
    assert len(set(sums)) == len(sums), "I must be Sidon"
    padsites = {v for c in pads for pr in pads[c] for v in pr}
    assert len(padsites) == 2 * sum(need.values()) and not padsites & Xs
    assert 3 * max(map(abs, padsites | Xs)) < A0
    core = Xs | padsites | set(I)
    shift = 1 - min(core)
    dummy = M - shift
    assert max(core) < dummy
    C = sorted(core | {dummy})
    return C, I, rec, pads, cls, shift, dummy


def make_row(name, a, b, sites, labels, active):
    adj, _ = family(a, b)
    n = len(adj)
    assert len(sites) == n == len(set(sites))
    want_F = {frozenset((sites[i], sites[j])) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1}
    X = sorted(sites)
    want_X = {frozenset((u, v)) for u, v in combinations(X, 2) if it.rels(u, v, labels)}
    assert want_X == want_F, "placement must induce F(a,b)"
    if active:
        ell, L = 26, 6
        M = ell ** 8
        C, I, rec, pads, cls, shift, dummy = active_layout(X, labels, ell ** 2, M)
    else:
        ell, L = 49, 7
        M = L ** 16
        C, I, rec, pads, cls, shift, dummy = it.build(X, labels, thresholds(L, "final")[3], L)
    assert (L - 1) ** 16 < M <= L ** 16 and (ell - 1) ** 8 < M <= ell ** 8
    sh = lambda e: frozenset(z + shift for z in e)
    row = dict(name=name, a=a, b=b, labels=labels, ell=ell, L=L, M=M,
               C=[c + shift for c in C], I=[v + shift for v in I], X={x + shift for x in X},
               rec={c: (p[0] + shift, p[1] + shift) for c, p in rec.items()},
               want_X={sh(e) for e in want_X}, want_pad={sh(p) for c in pads for p in pads[c]},
               dummy=dummy + shift, shift=shift,
               singles=[sum(len(it.rels(u, v, labels)) == 1 for u, v in cls[c]) for c in labels],
               npads=[len(pads[c]) for c in labels])
    assert min(row["C"]) == 1 and max(row["C"]) == M
    return row


def replay(row, table, idle):
    t0 = time.time()
    ell, L, labels = row["ell"], row["L"], row["labels"]
    level = ell if table == "ordinary" else L
    T1, T2, T3, T4, T5 = thresholds(level, table)
    C, I, X = row["C"], row["I"], row["X"]
    U, adj, F, E, origin, steps, nq = refine(C, I, level, table=table, check=True)
    queries = 0 if idle else len(labels)
    assert steps == queries + 1, steps
    # the deeper recorded pair holds the lexicographically first site, so it is queried first
    order = sorted(labels, key=lambda c: row["rec"][c])
    if queries:
        assert F == [v for c in order for v in row["rec"][c]], "query order"
        assert E == row["want_X"] | row["want_pad"], "terminal edge set"
        pair_of = {v: c for c, pr in row["rec"].items() for v in pr}
        shifted = lambda e: tuple(z - row["shift"] for z in sorted(e))
        for e, tag in origin.items():
            assert tag[0] == "4yes"
            c = pair_of[tag[1][0]]
            assert pair_of[tag[1][1]] == c and c in it.rels(*shifted(e), labels)
            # an edge with two labels is tagged by its first-queried label
            assert c == min((d for d in labels if d in it.rels(*shifted(e), labels)), key=order.index)
        assert all(adj[x] <= X for x in X)
        seen, st = {min(X)}, [min(X)]
        while st:
            for z in adj[st.pop()] - seen:
                seen.add(z)
                st.append(z)
        assert seen == X, "G[X] is one component on the prescribed sites"
        assert all(len(adj[v]) == 1 for v in U - X - {row["dummy"]}) and not adj[row["dummy"]]
    else:
        assert not F and not E and not origin
    assert U == set(C) - set(F), "no vertex removed"

    # terminality from scratch on the output: no triple is stored (every tag is 4yes)
    Delta = max(len(adj[v]) for v in U)
    assert Delta < T1 and Delta < L
    quads = additive_quads(sorted(U))
    free = [q for q in quads if not any(y in adj[x] for x, y in combinations(q, 2))]
    pl, vl = Counter(), Counter()
    for q in free:
        for p in combinations(q, 2):
            pl[p] += 1
        for v in q:
            vl[v] += 1
    mp, mv = max(pl.values(), default=0), max(vl.values(), default=0)
    assert mp < T4 and mv < T5
    m = ell ** 4                                            # m = sqrt(M) = ell^4
    n = len(U)
    assert n <= 24 * m and len(F) * level <= 12 * len(C)   # (T0)
    assert len(free) <= nq <= 24 * m * L ** 3               # (T2)
    rs = nonedge_peak(U, adj, difference=False)
    rd = nonedge_peak(U, adj, difference=True)
    J = 3 * ell ** 2 if table == "ordinary" else 12 * ell   # (T3) budget as in reachmob.replay
    assert max(2 * rs + 1, rd) <= J
    fs = {x + y for x, y in combinations(F, 2)}
    fd = {abs(x - y) for x, y in combinations(F, 2)}
    assert all(sum(e) in fs or max(e) - min(e) in fd for e in map(tuple, E))   # (T5)
    print(f"  {table} level={level} (T4,T5={T4},{T5}): queries={queries} F={len(F)} U={n} edges={len(E)} "
          f"= {len(row['want_X']) if queries else 0} + {len(row['want_pad']) if queries else 0} pads; "
          f"Delta={Delta} input_quads={nq} edge_free={len(free)} end pair/vertex load={mp}/{mv} "
          f"nonedge_sum/diff={rs}/{rd} J={J}", flush=True)
    print(f"    {row['name']} {table}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)
    return sorted(U | set(F))


def main():
    t0 = time.time()
    print("# REACHIND (t-cd79c89aad): INDUCED_TERM hosts through the ordinary stage, then the final table")
    for active in (False, True):
        for name, a, b, s, labels in it.rows():
            row = make_row(name, a, b, s, labels, active)
            lab = ", ".join(f"{'sum' if t == 'R' else 'len'} {v}" for t, v in labels)
            print(f"{'active' if active else 'published'} {name} F({a},{b}) [{lab}] M={row['M']} "
                  f"(ell,L)=({row['ell']},{row['L']}) sites={len(row['C'])} |X|={len(row['X'])} "
                  f"G[X] edges={len(row['want_X'])} single-label X-pairs={row['singles']} pads={row['npads']}",
                  flush=True)
            nxt = replay(row, "ordinary", idle=not active)
            assert nxt == row["C"]
            replay(row, "final", idle=False)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
