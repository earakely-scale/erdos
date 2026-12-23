"""INDUCED_TERM (Erdos #530, BOUND P9o, t-27b9863d2e): the F(a,b) placements of INDUCED_B / INDUCED5
occur as induced components of terminal graphs of the accepted refiner, on their own sites.

MOBTERM's construction with any finite label set: X = the placement's sites; one recorded pair per label
(sum s: f1 + f2 = s; length d: f2 - f1 = d), far out at scale A0 = L^16 // 12; pads of each label at
B0 * t (t from an Erdos-Turan Sidon set) until every label has >= T4 pairs; one dummy site so that max C = L^16.
The run is on C + shift (additive quadruples are translation invariant).  We assert: rule 4 answers "Yes"
exactly on the recorded pairs, nothing is removed, the terminal edge set is G[X] u pad K2s, G[X] equals F(a,b)
from cover.family (via induced.family), (T0)-(T2) bounds and ineligibility of every rule at the end.

Run (from this directory):  python3 -B induced_term.py > induced_term.log
Standard library + scipy (imported through mobterm -> ep); deterministic; timings on stderr only.
"""
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from reach_fastrefine import refine, thresholds, additive_quads
from mobterm import sidon_et
from induced import family
import induced_b
import induced5


def rels(u, v, labels):
    """Labels (('R', s) or ('T', d)) carried by the pair {u, v}."""
    return [c for c in labels if (c[0] == "R" and u + v == c[1]) or (c[0] == "T" and abs(u - v) == c[1])]


def build(X, labels, T4, L):
    Xs = set(X)
    span = max(X) + max(c[1] for c in labels)
    B0 = 4 * span + 1
    A0 = L ** 16 // 12
    cls = {c: [(u, v) for u, v in combinations(X, 2) if c in rels(u, v, labels)] for c in labels}
    # a pair carrying two labels becomes an edge when the first of its labels is answered, which kills its
    # quadruple with the other label's recorded pair: count only the single-label pairs of X toward T4
    single = {c: sum(len(rels(u, v, labels)) == 1 for u, v in cls[c]) for c in labels}
    need = {c: max(0, T4 - single[c]) for c in labels}
    T = iter(sidon_et(sum(need.values())))
    pads = {}
    for c in labels:
        pads[c] = []
        for _ in range(need[c]):
            t = next(T) * B0
            pads[c].append((c[1] - t, t) if c[0] == "R" else (t, t + c[1]))
    rec = {}
    for i, c in enumerate(labels, 1):
        f = -i * A0 - 7 ** i
        rec[c] = (f, -f + c[1]) if c[0] == "R" else (f, f + c[1])
    I = sorted(v for pr in rec.values() for v in pr)
    sums = [a + b for a, b in combinations(I, 2)] + [2 * a for a in I]
    assert len(set(sums)) == len(sums), "I must be Sidon"
    padsites = {v for c in pads for pr in pads[c] for v in pr}
    assert len(padsites) == 2 * sum(need.values()) and not padsites & Xs
    assert 3 * max(map(abs, padsites | Xs)) < A0
    core = Xs | padsites | set(I)
    shift = 1 - min(core)
    dummy = L ** 16 - shift
    assert max(core) < dummy
    C = sorted(core | {dummy})
    assert len(C) == len(Xs) + len(padsites) + len(I) + 1
    return C, I, rec, pads, cls, shift, dummy


def run(name, a, b, sites, labels, table, L, quiet=False):
    t0 = time.time()
    adj, _ = family(a, b)
    n = len(adj)
    assert len(sites) == n == len(set(sites))
    want_F = {frozenset((sites[i], sites[j])) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1}
    X = sorted(sites)
    Xs = set(X)
    want_X = {frozenset((u, v)) for u, v in combinations(X, 2) if rels(u, v, labels)}
    assert want_X == want_F, "placement must induce F(a,b)"
    T1, T2, T3, T4, T5 = thresholds(L, table)
    C, I, rec, pads, cls, shift, dummy = build(X, labels, T4, L)
    want_pad = {frozenset(pr) for c in pads for pr in pads[c]}

    Us, adjs, Fs, Es, origs, steps, nq = refine([c + shift for c in C], [v + shift for v in I], L, table=table)
    U = {u - shift for u in Us}
    adjr = {u - shift: {z - shift for z in adjs[u]} for u in Us}
    F = [f - shift for f in Fs]
    E = {frozenset(z - shift for z in e) for e in Es}
    origin = {frozenset(z - shift for z in e): (t, ()) if isinstance(t, str) else (t[0], tuple(z - shift for z in t[1]))
              for e, t in origs.items()}
    tags = Counter(t[0] for t in origin.values())
    if tags.keys() != {"4yes"} or steps != len(labels) + 1:
        other = sorted((sorted(e), t) for e, t in origin.items() if t[0] != "4yes")[:10]
        print(f"    DIAG {name} {table} L={L}: steps={steps} tags={dict(tags)} removed={len(set(C) - set(I) - U)} "
              f"F={sorted(F)} other={other}", file=sys.stderr, flush=True)

    assert sorted(F) == I, "F must be exactly the recorded sites"
    assert U == set(C) - set(I), "no vertex removed"
    assert steps == len(labels) + 1, steps
    assert E == want_X | want_pad, "terminal edge set"
    pair_of = {v: c for c, pr in rec.items() for v in pr}
    for e, tag in origin.items():
        assert tag[0] == "4yes"
        c = pair_of[tag[1][0]]
        assert pair_of[tag[1][1]] == c and c in rels(*sorted(e), labels)
    multi = sum(len(rels(*sorted(e), labels)) > 1 for e in want_X)
    assert all(adjr[x] <= Xs for x in X)                       # G[X] is a union of components
    assert all(len(adjr[v]) == 1 for v in U - Xs - {dummy}) and not adjr[dummy]
    comps, seen = 0, set()                                     # F(a,b) is connected: one component
    for x in X:
        if x in seen:
            continue
        comps += 1
        st = [x]
        seen.add(x)
        while st:
            for z in adjr[st.pop()]:
                if z not in seen:
                    seen.add(z)
                    st.append(z)
    assert comps == 1 and seen == Xs

    m = L ** 8
    n0 = 24 * m
    assert len(U) <= n0 and len(F) <= 12 * len(C) // L                # (T0)
    Delta = max(len(adjr[v]) for v in U)
    assert Delta < T1                                                  # (T1), rule 1 ineligible
    quads = additive_quads(sorted(U))
    free = [q for q in quads if not any(y in adjr[x] for x, y in combinations(q, 2))]
    Q4 = n0 * L ** 3
    assert len(free) <= Q4                                             # (T2)
    pl, vl = Counter(), Counter()
    for q in free:
        for p in combinations(q, 2):
            pl[p] += 1
        for v in q:
            vl[v] += 1
    mp, mv = max(pl.values(), default=0), max(vl.values(), default=0)
    assert mp < T4 and mv < T5                                         # rules 4, 5 ineligible
    # no rule-5 "Yes" happened (every origin tag is 4yes), so no triple is stored: rules 2, 3 ineligible.
    fs = {x + y for x, y in combinations(F, 2)}
    fd = {abs(x - y) for x, y in combinations(F, 2)}
    assert all(sum(e) in fs or max(e) - min(e) in fd for e in map(tuple, E))   # (T5) record pairs

    if quiet:
        return len(C), mp, mv
    lab = ", ".join(f"{'sum' if t == 'R' else 'len'} {v}" for t, v in labels)
    print(f"{name} F({a},{b}) labels [{lab}] table={table} L={L} (T1..T5={T1},{T2},{T3},{T4},{T5}):", flush=True)
    print(f"    |X|={len(X)} |C|={len(C)} additive 4-sets of C={nq}; X-pairs per label={[len(cls[c]) for c in labels]}, "
          f"pads={[len(pads[c]) for c in labels]}")
    print(f"    recorded pairs (own coordinates): {[rec[c] for c in labels]}; run on C + {shift}")
    print(f"    run: {len(labels)} rule-4 'Yes', 0 removals, {steps} steps; |U|={len(U)}")
    print(f"    terminal: |E|={len(E)} = {len(want_X)} (G[X] = F({a},{b}), one component, {multi} edge(s) with two labels)"
          f" + {len(want_pad)} pad K2s; Delta={Delta} < T1; edge-free 4-sets={len(free)} <= Q4={Q4}; "
          f"max pair load {mp} < T4, max vertex load {mv} < T5")
    print(f"{name} F({a},{b}) {table} L={L}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)


def rows():
    s, sums, lens = induced_b.realization(5, 15)
    yield "INDUCED_B", 5, 15, s, [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])]
    s, lens = induced5.realization(5, 13)
    yield "INDUCED5", 5, 13, s, [("T", d) for d in lens]


if __name__ == "__main__":
    t0 = time.time()
    print("# INDUCED_TERM (t-27b9863d2e): F(a,b) placements as terminal components of the accepted refiner")
    want = sys.argv[1:]
    for name, a, b, s, labels in rows() if not want or want != ["sweep"] else ():
        for table, L in (("final", 7), ("ordinary", 12)):
            if want and f"{name}:{table}" not in want:
                continue
            run(name, a, b, s, labels, table, L)
    if not want or "sweep" in want:
        # every odd pair 5 <= a <= b <= 21 of both placements, ordinary table at L = 12 (one line per pair)
        print("# sweep: ordinary table, L = 12, odd 5 <= a <= b <= 21 (|C|, max pair / vertex load at the end)")
        nb = n5 = 0
        for a in range(5, 22, 2):
            line = []
            for b in range(a, 22, 2):
                s, sums, lens = induced_b.realization(a, b)
                rb = run("INDUCED_B", a, b, s, [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])],
                         "ordinary", 12, quiet=True)
                nb += 1
                out = f"({a},{b}) B {rb[0]} {rb[1]}/{rb[2]}"
                if b >= 7:
                    s5, lens5 = induced5.realization(a, b)
                    r5 = run("INDUCED5", a, b, s5, [("T", d) for d in lens5], "ordinary", 12, quiet=True)
                    n5 += 1
                    out += f" 5 {r5[0]} {r5[1]}/{r5[2]}"
                line.append(out)
            print("    " + "; ".join(line))
        assert (nb, n5) == (45, 44)
        print("sweep: all 45 INDUCED_B pairs and 44 INDUCED5 pairs (b >= 7) passed every assertion")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
