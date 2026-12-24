"""REACHIND12 (Erdos #530, BOUND P5q, t-929c32b2a5): the active pad layout at intermediate layout thresholds
l^2 - max mu <= T4^lay < l^2 (REACHIND9 section 6 [open]).

  1. Lemma A on the two active rows and every in-scope REACHIND6 sweep core (C3-act: max label < 149 and
     hi - lo < 149): for every T in [l^2 - max_c mu_c - 1, l^2], reachind.active_layout's pads give
     D_c = max(x_c, T + mu_c) and single_c + m_c = max(single_c, T), and Q(T) = {c : D_c >= l^2} equals
     {c : x_c >= l^2} u {c : mu_c >= l^2 - T}; depth-down-closure of Q(T) recorded.
  2. exact runs at every intermediate T (here only T = l^2 - 1 = 675 on INDUCED_B cores, since mu in {0,1}):
     all additive four-sets enumerated, initial recorded-pair loads and strays measured, the unchanged refiner
     run at the ordinary table (l = 26), and its queries, edges and end loads compared with Theorem B's
     greedy prediction and bounds.

Imports reach_fastrefine, induced_term, reachind, reachind10, induced_b, induced5 unchanged.  Deterministic;
timings on stderr only; refuses to run without assertions.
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
from reachind import active_layout
from reachind10 import sweep

ELL = 26
M = ELL ** 8
T1, T2, T3, T4, T5 = thresholds(ELL, "ordinary")
assert T4 == ELL ** 2


def classes(X, labels):
    cls = {c: [frozenset(e) for e in combinations(X, 2) if c in it.rels(*e, labels)] for c in labels}
    lab = Counter(e for c in labels for e in cls[c])
    x = {c: len(cls[c]) for c in labels}
    single = {c: sum(lab[e] == 1 for e in cls[c]) for c in labels}
    mu = {c: x[c] - single[c] for c in labels}
    return cls, lab, x, single, mu


def in_scope(X, labels):
    V = max(v for _, v in labels)
    return V < 149 and max(max(X), V) - min(min(X), 0) < 149


def down_closed(Q, labels):
    """depth-down-closed (REACHIND4): c_i in Q and j > i imply c_j in Q (labels in depth order c_1, c_2, ...)."""
    idx = [i for i, c in enumerate(labels) if c in Q]
    return not idx or all(c in Q for c in labels[min(idx):])


def lemma_a(tag, X, labels, show):
    cls, lab, x, single, mu = classes(X, labels)
    mmax = max(mu.values())
    out = []
    for T in range(T4 - mmax - 1, T4 + 1):
        _, _, rec, pads, cls2, _, _ = active_layout(X, labels, T, M)
        m = {c: len(pads[c]) for c in labels}
        D = {c: x[c] + m[c] for c in labels}
        assert all(D[c] == max(x[c], T + mu[c]) for c in labels), "Lemma A: D_c"
        assert all(single[c] + m[c] == max(single[c], T) for c in labels), "Lemma A: single_c + m_c"
        Q = [c for c in labels if D[c] >= T4]
        assert Q == [c for c in labels if x[c] >= T4 or mu[c] >= T4 - T], "Lemma A: Q(T)"
        kind = "idle" if not Q else "active" if len(Q) == len(labels) else "mixed"
        if T < T4 and T > T4 - mmax - 1:
            assert kind != "idle"
        if T == T4 - mmax - 1:
            assert kind == "idle"
        out.append((T, kind, [labels.index(c) + 1 for c in Q], down_closed(Q, labels)))
    if show:
        print(f"  {tag}: x={[x[c] for c in labels]} mu={[mu[c] for c in labels]} " +
              "; ".join(f"T={T}: Q={q or '{}'} ({k}{', down-closed' if dc else ', NOT down-closed'})"
                        for T, k, q, dc in out))
    return mu, out


def exact(tag, X, labels, T):
    """Build the active layout at T4^lay = T, enumerate all additive four-sets, run the unchanged refiner."""
    t0 = time.time()
    cls, lab, x, single, mu = classes(X, labels)
    C0, I0, rec0, pads0, _, shift, dummy = active_layout(X, labels, T, M)
    C = [v + shift for v in C0]
    I = sorted(v + shift for v in I0)
    assert min(C) == 1 and max(C) == M
    rec = {c: frozenset(v + shift for v in p) for c, p in rec0.items()}
    owner = {v: c for c, p in rec.items() for v in p}
    Xs = {v + shift for v in X}
    m = {c: len(pads0[c]) for c in labels}
    D = {c: x[c] + m[c] for c in labels}
    xpairs = {c: {frozenset(v + shift for v in e) for e in cls[c]} for c in labels}
    padset = {c: {frozenset(v + shift for v in p) for p in pads0[c]} for c in labels}
    depth = sorted(labels, key=lambda c: min(rec[c]))          # deepest first = lexicographic order
    assert depth == labels[::-1]
    quads = additive_quads(C)
    through = {c: [] for c in labels}      # four-sets containing rec(c)
    rstray = []
    for q in quads:
        S = set(q)
        cs = {owner[v] for v in S if v in owner}
        for c in cs:
            if rec[c] <= S:
                through[c].append(S)
        if len(cs) > 1:
            rstray.append((S, cs))
    init = {c: len(through[c]) for c in labels}
    sr = {c: sum(1 for S, cs in rstray if rec[c] <= S) for c in labels}
    assert all(init[c] == D[c] + sr[c] for c in labels), "rec(c) initial load = D_c + R-strays through it"
    # greedy prediction (Theorem B): deepest first, c queried iff its live load at its turn reaches l^2
    Qp, removed, edges = [], set(), set()
    for c in depth:
        live = [S for S in through[c] if not S & removed and
                not any(frozenset(p) in edges for p in combinations(S, 2))]
        if init[c] >= T4 and len(live) >= T4:
            Qp.append(c)
            removed |= rec[c]
            for S in live:
                edges.add(frozenset(S - rec[c]))
    pred_live = {}
    U, adj, F, E, origin, steps, nq = refine(C, I, ELL, table="ordinary", check=True)
    Qr = [owner[F[i]] for i in range(0, len(F), 2)]
    assert all(rec[c] == {F[2 * i], F[2 * i + 1]} for i, c in enumerate(Qr))
    assert Qr == Qp, ("greedy prediction", Qr, Qp)
    gone = sorted(set(C) - U - set(F))
    tg = lambda t: t if isinstance(t, str) else t[0]
    tags = Counter(tg(t) for t in origin.values())
    print(f"    refiner: steps={steps} queries={nq} |F|={len(F)} removed outside F={len(gone)} "
          f"{[(v, 'X' if v in Xs else 'rec' if v in owner else 'pad/dummy') for v in gone[:6]]} edge tags={dict(sorted(tags.items()))}")
    bad = [e for e in E if any(v in owner for v in e)]
    kind = lambda v: (f"rec(c{labels.index(owner[v]) + 1})" if v in owner else f"X:{v - shift}" if v in Xs
                      else "pad" if v != dummy + shift else "dummy")
    for e, t in sorted(origin.items(), key=lambda kv: sorted(kv[0])):
        if tg(t) != "4yes" or e in bad:
            print(f"    edge {sorted(kind(v) for v in e)} tag={tg(t)}")
    want_E = {e for c in Qr for e in xpairs[c]} | {p for c in Qr for p in padset[c]}
    free = [qq for qq in additive_quads(sorted(U)) if not any(b in adj[a] for a, b in combinations(qq, 2))]
    epl, evl = Counter(), Counter()
    for qq in free:
        for pr in combinations(qq, 2):
            epl[pr] += 1
        for v in qq:
            evl[v] += 1
    mp, mv = max(epl.values(), default=0), max(evl.values(), default=0)
    recl = {c: epl[tuple(sorted(rec[c]))] for c in labels if c not in Qr}
    # Theorem B's (G2*) without the stray term: P** - sigma_P from the parameters and the measured Q*
    Xl = sorted(X)
    R = (max(Counter(u + v for u, v in combinations(Xl, 2)).values()) +
         max(Counter(v - u for u, v in combinations(Xl, 2)).values()))
    bQ = {c: sum(1 for e in cls[c] if any(d in Qr for d in it.rels(*sorted(e), labels))) for c in labels}
    Pxx = max([2] + [D[c] - bQ[c] for c in labels if c not in Qr] +
              [R - 2 + sum(m[c] + 1 for c in it.rels(u, v, labels) if c not in Qr) for u, v in combinations(Xl, 2)])
    g2 = Pxx < T4
    if not bad:
        assert g2 or tags.get("4no", 0) > 0
        assert not g2 or (tags.get("4no", 0) == 0 and steps == len(Qr) + 1 and E == want_E), "Theorem B"
    print(f"    (NQ*) {'holds' if not bad else 'FAILS'}: Q*={[labels.index(c) + 1 for c in Qr]}; R={R}; "
          f"P** - sigma_P = {Pxx} {'<' if g2 else '>='} {T4}: (G2*) {'holds' if g2 else 'FAILS'}")
    fmt = lambda d: "[" + ", ".join(str(d[c]) for c in labels) + "]"
    print(f"  {tag} T={T}: x={fmt(x)} mu={fmt(mu)} m={fmt(m)} D={fmt(D)} R-strays through rec={fmt(sr)} "
          f"initial rec loads={fmt(init)}")
    print(f"    Q(T)={[labels.index(c) + 1 for c in labels if D[c] >= T4]} -> greedy prediction = refiner queries "
          f"{[labels.index(c) + 1 for c in Qr]} (steps={steps}); edges={len(E)} "
          f"(= completions of the queried labels: {E == want_E}); edges on recorded sites: {len(bad)}; "
          f"end loads pair/vertex={mp}/{mv} (< {T4}/{T5}: {mp < T4 and mv < T5}); live rec loads of unqueried "
          f"labels={ {labels.index(c) + 1: k for c, k in recl.items()} }")
    print(f"    [{tag} T={T}: {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    return dict(steps=steps, gone=gone, tags=tags, Qr=Qr, bad=bad, okE=E == want_E, mp=mp, mv=mv, D=D, sr=sr, init=init, recl=recl, m=m, x=x,
                single=single, mu=mu)


def main():
    t0 = time.time()
    print("# REACHIND12 (t-929c32b2a5): active pad layout at intermediate T4^lay, l = 26 (ordinary T4 = 676)")
    print("1. Lemma A: D_c, single_c + m_c and Q(T) on the two active rows and the in-scope sweep cores")
    cores = [(f"active {n} F({a},{b})", sorted(s), l) for n, a, b, s, l in it.rows()]
    cores += [(tag, X, l) for tag, X, l in sweep() if in_scope(X, l)]
    assert len(cores) == 2 + 41
    mixed, tally = [], Counter()
    for tag, X, labels in cores:
        mu, res = lemma_a(tag, X, labels, tag.startswith("active") or tag.endswith(("F(5,5)", "F(5,7)")))
        tally[tuple(mu[c] for c in labels)] += 1
        for T, kind, q, dc in res:
            if kind == "mixed":
                mixed.append((tag, X, labels, T, q, dc))
    print(f"   mu vectors (depth order c_1..c_K): {dict(sorted(tally.items()))}")
    print(f"   mixed (core, T) pairs: {len(mixed)}; down-closed among them: {sum(dc for *_, dc in mixed)}; "
          f"distinct (T, Q): {sorted({(T, tuple(q)) for _, _, _, T, q, _ in mixed})}")
    assert all(T == T4 - 1 and q == [2, 4] and not dc for _, _, _, T, q, dc in mixed)
    print("2. exact runs at the intermediate T (refiner unchanged, ordinary table, l = 26)")
    for tag, X, labels, T, q, dc in mixed:
        if tag.startswith("active") or tag.endswith(("F(5,5)", "F(7,7)")):
            r = exact(tag, X, labels, T)
            assert r["Qr"] != [c for c in labels if r["D"][c] >= T4], "REACHIND2's Q(T) is not what is queried"
            if r["sr"][labels[0]]:
                assert r["Qr"] == [labels[3], labels[0]] and r["bad"], "Q* = {c4, c1} violates (N_Q): edges on rec"
            else:
                assert r["Qr"] == [labels[3]] and not r["bad"] and r["tags"].get("4no", 0) > 0, "(G2*) fails"
    print("3. constructed variant: active INDUCED_B F(5,15) with labels reordered to depth order (c1, c3, c2, c4),")
    print("   so that mu = (0,0,1,1) is non-decreasing and Q(675) = {c3', c4'} is down-closed (Lemma A.3)")
    n, a, b, s, labels = next(it.rows())
    lb = [labels[0], labels[2], labels[1], labels[3]]
    mu, res = lemma_a("reordered INDUCED_B F(5,15)", sorted(s), lb, True)
    assert [(T, q, dc) for T, _, q, dc in res if T == T4 - 1] == [(T4 - 1, [3, 4], True)]
    r = exact("reordered INDUCED_B F(5,15)", sorted(s), lb, T4 - 1)
    assert r["Qr"] == [lb[3], lb[0]] and r["bad"], "even a down-closed Q(T) is not what is queried"
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
