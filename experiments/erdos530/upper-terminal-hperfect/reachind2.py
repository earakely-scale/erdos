"""REACHIND2 (Erdos #530, BOUND P5f, t-999a81f094): the ordinary stage on MOBTERM/INDUCED_TERM-style padded
inputs, checked on REACHIND's four rows.

For each row (reachind.make_row, unchanged) this script
  1. checks the structural hypothesis (S) of REACHIND2.md section 1 on ALL additive four-sets of the input C:
     (S1) a four-set with a recorded site is one recorded pair plus a completion of that pair's label
          (an X-pair carrying the label, or a pad of the label);
     (S2) the dummy lies in no four-set;
     (S3) a four-set of C \\ I touching a pad is that pad plus a completion of the pad's label;
     (S4) taking recorded pairs by depth (least site), each one's least site is the least site of C minus the
          deeper recorded pairs;
     and that every pad carries exactly its own label;
  2. computes the lemma's quantities (x_c, single_c, m_c, D_c = x_c + m_c, Q = {c : D_c >= ell^2}, Delta, R, n)
     and the paper bounds P*, V* on the loads at the end of the Q-queries, asserts the hypotheses (G0)-(G3);
  3. checks that every initial pair / vertex load obeys the lemma's per-class bounds (section 2);
  4. runs the unchanged refiner at the ordinary table and asserts the lemma's conclusion: exactly the labels of Q
     are queried, deepest first, one rule-4 "Yes" each, F = their recorded pairs, nothing removed, F u U = C,
     edges = X-pairs carrying a Q label u pads of Q labels, end loads <= P*, V*.

Run (from this directory):  python3 -B reachind2.py > reachind2.log
Imports reach_fastrefine, reachind, induced_term unchanged.  Deterministic; timings on stderr only.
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
import induced_term as it
from reachind import make_row


def check_row(row):
    t0 = time.time()
    ell, labels, shift = row["ell"], row["labels"], row["shift"]
    T1, T2, T3, T4, T5 = thresholds(ell, "ordinary")
    C, I, X = row["C"], set(row["I"]), row["X"]
    rels = lambda e: it.rels(*sorted(z - shift for z in e), labels)
    rec = {c: frozenset(p) for c, p in row["rec"].items()}
    label_of_rec = {v: c for c, p in rec.items() for v in p}
    pads = [frozenset(p) for p in row["want_pad"]]
    pad_label = {}
    for p in pads:
        r = rels(p)
        assert len(r) == 1, "a pad carries exactly its own label"
        pad_label[p] = r[0]
    pad_of = {v: p for p in pads for v in p}
    assert len(pad_of) == 2 * len(pads) and not set(pad_of) & (X | I)
    xpairs = {c: [frozenset(e) for e in combinations(sorted(X), 2) if c in rels(e)] for c in labels}
    lab_x = Counter()
    for c in labels:
        for e in xpairs[c]:
            lab_x[e] += 1
    n = len(X)
    x = {c: len(xpairs[c]) for c in labels}
    single = {c: sum(lab_x[e] == 1 for e in xpairs[c]) for c in labels}
    m = {c: sum(pad_label[p] == c for p in pads) for c in labels}
    D = {c: x[c] + m[c] for c in labels}
    Xs = sorted(X)
    sumc = Counter(a + b for a, b in combinations(Xs, 2))
    difc = Counter(b - a for a, b in combinations(Xs, 2))
    rs, rd = max(sumc.values()), max(difc.values())
    R = rs + rd
    G = {e for c in labels for e in xpairs[c]}
    deg = Counter(v for e in G for v in e)
    Delta = max(deg.values())

    # (S4): recorded first sites are the smallest sites, deepest label first
    rest = set(C)
    for p in sorted(rec.values(), key=min):
        assert min(p) == min(rest), "(S4)"
        rest -= p

    # (S1)-(S3) on all additive four-sets of C
    quads = additive_quads(C)
    completes = lambda q, c: (q <= X and c in rels(q)) or pad_label.get(q) == c
    Q = [c for c in labels if D[c] >= T4]
    out = [c for c in labels if c not in Q]
    strays, spl, svl, live_pl, live_vl = [], Counter(), Counter(), Counter(), Counter()

    def stray(qd, cs):
        """A four-set of neither normal shape.  It survives the Q-queries if it meets no recorded pair of Q."""
        strays.append(qd)
        live = not any(c in Q for c in cs)
        for pr in combinations(qd, 2):
            spl[pr] += 1
            live_pl[pr] += live
        for v in qd:
            svl[v] += 1
            live_vl[v] += live
    pl, vl = Counter(), Counter()
    for qd in quads:
        S = set(qd)
        assert row["dummy"] not in S, "(S2)"
        Ir = S & I
        if Ir:
            cs = {label_of_rec[v] for v in Ir}
            if len(cs) > 1:
                # a stray four-set: (S1) asks that it contain a site of a recorded pair deeper than every
                # recorded pair it contains whole, so it is dead before that pair's query
                for c in cs:
                    if c in Q and rec[c] <= S:
                        assert any(d in Q and min(rec[d]) < min(rec[c]) for d in cs), "(S1*): stray four-set"
                stray(qd, cs)
            else:
                c = cs.pop()
                assert Ir == rec[c], "(S1): both sites of the recorded pair"
                assert completes(frozenset(S - Ir), c), "(S1): completion of the label"
        else:
            ps = {pad_of[v] for v in S if v in pad_of}
            if ps and not any(p <= S and completes(frozenset(S - p), pad_label[p]) for p in ps):
                stray(qd, set())
        for pr in combinations(qd, 2):
            pl[pr] += 1
        for v in qd:
            vl[v] += 1

    # section 2: initial per-class load bounds
    for (a, b), k in pl.items():
        e = frozenset((a, b))
        k -= spl[(a, b)]
        if e in rec.values():
            assert k == D[label_of_rec[a]]
        elif e in pad_label:
            assert k == D[pad_label[e]]
        elif e <= X:
            assert k <= R - 2 + sum(m[c] + 1 for c in rels(e))
        elif (a in I) != (b in I) or (a in pad_of) or (b in pad_of):
            assert k <= 2, (a, b, k)
        elif a in I and b in I:
            assert k == 0, (a, b, k)
        else:
            raise AssertionError(("unclassified pair", a, b))
        if (a in I or b in I) and e not in rec.values():
            assert k + spl[(a, b)] < T4, "a pair with a recorded site, other than a recorded pair, is never eligible"
    for v, k in vl.items():
        k -= svl[v]
        if v in I:
            assert k == D[label_of_rec[v]]
        elif v in pad_of:
            assert k == D[pad_label[pad_of[v]]]
        else:
            assert v in X
            assert 3 * k <= (n - 1) * (R - 2) + 3 * sum(m[c] + 1 for e in G if v in e for c in rels(e))

    # the lemma's hypotheses; sigma = largest stray load on a pair / vertex (counted only if a stray survives the
    # Q-queries, i.e. meets no recorded pair of a Q label)
    sp = max(live_pl.values(), default=0)
    sv = max(live_vl.values(), default=0)
    for c in Q:   # (G0'): the recorded pair is initially eligible
        assert D[c] + spl[tuple(sorted(rec[c]))] >= T4
    assert all(single[c] + m[c] >= T4 for c in Q), "(G0)"
    assert Delta < T1 and 2 < T4, "(G1)"
    Pstar = max([R - 2 + sum(m[c] + 1 for c in rels(e) if c in out) for e in map(frozenset, combinations(Xs, 2))]
                + [D[c] for c in out] + [2]) + sp
    Vx = max(((n - 1) * (R - 2) + 3 * sum(m[c] + 1 for e in G if v in e for c in rels(e) if c in out)) // 3
             for v in X)
    Vstar = max([Vx] + [D[c] for c in out]) + sv
    assert Pstar < T4, "(G2)"
    assert Vstar < T5, "(G3)"

    # the conclusion, by the unchanged refiner
    U, adj, F, E, origin, steps, nq = refine(C, sorted(I), ell, table="ordinary", check=True)
    order = sorted(Q, key=lambda c: min(rec[c]))
    assert steps == len(Q) + 1
    assert F == [v for c in order for v in sorted(rec[c])], "query order"
    assert U == set(C) - set(F) and sorted(U | set(F)) == C, "nothing removed"
    want_E = {e for c in Q for e in xpairs[c]} | {p for p in pads if pad_label[p] in Q}
    assert E == want_E, "edge set"
    assert all(t[0] == "4yes" for t in origin.values())
    free = [q for q in additive_quads(sorted(U)) if not any(b in adj[a] for a, b in combinations(q, 2))]
    epl, evl = Counter(), Counter()
    for q in free:
        for pr in combinations(q, 2):
            epl[pr] += 1
        for v in q:
            evl[v] += 1
    mp, mv = max(epl.values(), default=0), max(evl.values(), default=0)
    assert mp <= Pstar and mv <= Vstar
    fmt = lambda d: "[" + ", ".join(str(d[c]) for c in labels) + "]"
    print(f"  ell={ell} T4/T5={T4}/{T5} n={n} Delta={Delta} R={rs}+{rd}={R} x={fmt(x)} single={fmt(single)} "
          f"m={fmt(m)} D={fmt(D)}")
    print(f"  four-sets={len(quads)} stray={len(strays)} (max {max(spl.values(), default=0)} per pair, "
          f"{max(svl.values(), default=0)} per vertex; surviving the Q-queries: {sp} per pair, {sv} per vertex) (S1*)-(S4) hold; initial max pair/vertex load={max(pl.values())}/"
          f"{max(vl.values())} within the section-2 bounds")
    print(f"  Q={len(Q)} of {len(labels)} labels; P*={Pstar} < {T4}, V*={Vstar} < {T5}; refiner: steps={steps} "
          f"F={len(F)} edges={len(E)} end pair/vertex load={mp}/{mv} <= P*/V*")
    print(f"    {row['name']}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)


def main():
    t0 = time.time()
    print("# REACHIND2 (t-999a81f094): the ordinary-stage lemma checked on REACHIND's four rows")
    for active in (False, True):
        for name, a, b, s, labels in it.rows():
            row = make_row(name, a, b, s, labels, active)
            print(f"{'active' if active else 'published'} {name} F({a},{b}) M={row['M']} sites={len(row['C'])}",
                  flush=True)
            check_row(row)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
