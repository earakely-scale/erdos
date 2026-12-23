"""INDUCED_TERM2 (Erdos #530, BOUND P5d, t-cfe2458a53): the separated construction of INDUCED_TERM2.md,
checked exactly on new pairs (a, b) with a + b > 42 at the level L(a, b) that the note's condition (1) gives.

Host: core X (the placement's sites, INDUCED_B or INDUCED5), one recorded pair per label with high digit
5^(i-1) * A (A = L^16 // (4 * 5^(K-1))), pads of each label at B * t with translated Sidon indices t (as in
MOBTERM_LK), and one dummy at L^16 after the shift.  We assert the lemmas of the note directly (digit separation,
the dummy and the pads in no edge-free four-set at the end, competing record loads <= 2), then run the accepted
refiner reach_fastrefine.refine unchanged and assert: K rule-4 "Yes" answers on the recorded pairs in the order
of the note, no removal, terminal edge set = F(a,b) on X plus the pad K2s, (T0), (T1), (T2), (T5) and
ineligibility of every rule.

Run (from this directory):  python3 -B induced_term2.py > induced_term2.log
Standard library + scipy (imported through induced_term -> mobterm -> ep); deterministic; timings on stderr only.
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
from induced import family
from induced_term import rels
import induced_b
import induced5


def is_prime(p):
    return p >= 2 and all(p % q for q in range(2, int(p ** 0.5) + 1))


def indices(m):
    """MOBTERM_LK's translated Sidon indices: t_j = h + e_j, e_j = 2pj + (j^2 mod p) + 1, p least prime >= m."""
    if m == 0:
        return []
    p = m
    while not is_prime(p):
        p += 1
    e = [2 * p * j + (j * j % p) + 1 for j in range(m)]
    h = max(e)
    return [h + x for x in e]


def mults(X):
    """Largest sum multiplicity r_s and largest positive-difference multiplicity r_d over pairs of X."""
    s = Counter(u + v for u, v in combinations(X, 2))
    d = Counter(abs(u - v) for u, v in combinations(X, 2))
    return max(s.values()), max(d.values())


def plan(X, labels, L, table):
    """Pads, records and the quantities of condition (1) at level L."""
    T1, T2, T3, T4, T5 = thresholds(L, table)
    K = len(labels)
    Lam = max(c[1] for c in labels)
    W = max(map(abs, X))
    single = {c: sum(len(rels(u, v, labels)) == 1 for u, v in combinations(X, 2) if c in rels(u, v, labels))
              for c in labels}
    need = {c: max(0, T4 - single[c]) for c in labels}
    t = iter(indices(sum(need.values())))
    B = 4 * (W + Lam) + 1
    pads = {c: [] for c in labels}
    for c in labels:
        for _ in range(need[c]):
            u = B * next(t)
            pads[c].append((c[1] - u, u) if c[0] == "R" else (u, u + c[1]))
    H = max([W] + [abs(v) for c in pads for pr in pads[c] for v in pr])
    A = L ** 16 // (4 * 5 ** (K - 1))
    rec = {}
    for i, c in enumerate(labels, 1):
        f = -(5 ** (i - 1)) * A
        rec[c] = (f, c[1] - f) if c[0] == "R" else (f, f + c[1])
    return dict(T=(T1, T2, T3, T4, T5), Lam=Lam, W=W, B=B, H=H, A=A, pads=pads, rec=rec, single=single, need=need)


def level(X, labels, Delta, table):
    """L(a,b): the least L >= 4 with Delta < T1, R < T4, (n-1) R < 3 T5 and 4 (H + Lam) < A."""
    n = len(X)
    rs, rd = mults(X)
    R = rs + rd
    L = 4
    while True:
        P = plan(X, labels, L, table)
        T1, _, _, T4, T5 = P["T"]
        if Delta < T1 and R < T4 and (n - 1) * R < 3 * T5 and 4 * (P["H"] + P["Lam"]) < P["A"]:
            return L, R, P
        L += 1


def closed_form(a, b, table):
    """The note's sec. 4 bound: every integer L >= this satisfies (1) (uses W + Lam + 1 <= 5(a+1)(b+1), K <= 4)."""
    n = a + b + 2
    X5 = 5 * (a + 1) * (b + 1)
    c2, c3, c12 = (3 * n, 2, 2 ** 21) if table == "ordinary" else (3 * n, 32, 2 ** 29)
    L = 4
    while not (c3 * L * L >= c2 and (L ** 3 * (2 if table == "ordinary" else 2048) >= n * n) and L ** 12 >= c12 * X5):
        L += 1
    return L


def run(name, a, b, sites, labels, table):
    t0 = time.time()
    adj, _ = family(a, b)
    n = len(adj)
    assert len(sites) == n == len(set(sites))
    X = sorted(sites)
    Xs = set(X)
    want_F = {frozenset((sites[i], sites[j])) for i in range(n) for j in range(i + 1, n) if adj[i] >> j & 1}
    want_X = {frozenset((u, v)) for u, v in combinations(X, 2) if rels(u, v, labels)}
    assert want_X == want_F, "placement must induce F(a,b)"
    Delta = max(sum(x in e for e in want_X) for x in X)
    L, R, P = level(X, labels, Delta, table)
    assert len(labels) <= 4 and Delta == 3 and max(map(abs, X)) + max(c[1] for c in labels) + 1 <= 5 * (a + 1) * (b + 1)
    assert L <= closed_form(a, b, table)
    T1, T2, T3, T4, T5 = P["T"]
    A, pads, rec = P["A"], P["pads"], P["rec"]
    K = len(labels)
    I = sorted(v for pr in rec.values() for v in pr)
    padsites = {v for c in pads for pr in pads[c] for v in pr}
    assert len(padsites) == 2 * sum(P["need"].values()) and not padsites & Xs and not set(I) & (Xs | padsites)
    # digit separation: every non-record site and every label has magnitude <= H + Lam < A / 4
    assert 4 * (max(map(abs, Xs | padsites)) + P["Lam"]) < A
    sums = [x + y for x, y in combinations(I, 2)] + [2 * x for x in I]
    assert len(set(sums)) == len(sums), "I must be Sidon"
    core = Xs | padsites | set(I)
    dummy = L ** 16 + min(core) - 1                      # max C - min C = L^16 - 1
    assert dummy > max(core) and dummy + min(core) > 2 * max(core)   # the dummy lies in no four-set (note, sec. 3)
    C = sorted(core | {dummy})
    shift = 1 - min(C)
    assert min(C) == rec[labels[-1]][0] and max(C) + shift == L ** 16

    quads = additive_quads(C)
    # every four-set with a record contains a complete recorded pair and two sites of its label (lemma 2)
    recof = {v: c for c, pr in rec.items() for v in pr}
    rload = Counter()
    for q in quads:
        rs = [v for v in q if v in recof]
        if not rs:
            continue
        assert len(rs) == 2 and recof[rs[0]] == recof[rs[1]], q
        z = [v for v in q if v not in recof]
        assert recof[rs[0]] in rels(*z, labels[:0] + [recof[rs[0]]]) and dummy not in z
        for v in rs:
            rload[(v, z[0])] += 1
            rload[(v, z[1])] += 1
    assert max(rload.values()) <= 2                      # competing pairs (record, other site): load <= 2 < T4
    del quads

    Us, adjs, Fs, Es, origs, steps, nq = refine([c + shift for c in C], [v + shift for v in I], L, table=table)
    U = {u - shift for u in Us}
    adjr = {u - shift: {z - shift for z in adjs[u]} for u in Us}
    F = [f - shift for f in Fs]
    E = {frozenset(z - shift for z in e) for e in Es}
    origin = {frozenset(z - shift for z in e): (t, ()) if isinstance(t, str) else (t[0], tuple(z - shift for z in t[1]))
              for e, t in origs.items()}
    want_pad = {frozenset(pr) for c in pads for pr in pads[c]}
    assert sorted(F) == I and U == set(C) - set(I), "records recorded, nothing removed"
    order = [rec[c] for c in reversed(labels)]
    assert F == [v for pr in order for v in pr], "queries in the order of the note (label K first)"
    assert steps == K + 1
    assert E == want_X | want_pad, "terminal edge set"
    for e, tag in origin.items():
        assert tag[0] == "4yes" and recof[tag[1][0]] == recof[tag[1][1]] and recof[tag[1][0]] in rels(*sorted(e), labels)
    assert all(adjr[x] <= Xs for x in X) and all(len(adjr[v]) == 1 for v in padsites) and not adjr[dummy]
    seen, st = {X[0]}, [X[0]]
    while st:
        for z in adjr[st.pop()]:
            if z not in seen:
                seen.add(z)
                st.append(z)
    assert seen == Xs, "G[X] is one component"

    m = L ** 8
    n0 = 24 * m
    assert len(U) <= n0 and len(F) <= 12 * len(C) // L                       # (T0)
    D = max(len(adjr[v]) for v in U)
    assert D == Delta < T1                                                   # (T1), rule 1
    quadsU = additive_quads(sorted(U))
    free = [q for q in quadsU if not any(y in adjr[x] for x, y in combinations(q, 2))]
    assert all(set(q) <= Xs for q in free), "edge-free four-sets lie in X (pads, dummy: lemma 1, 3)"
    assert len(free) <= n0 * L ** 3                                          # (T2)
    pl, vl = Counter(), Counter()
    for q in free:
        for p in combinations(q, 2):
            pl[p] += 1
        for v in q:
            vl[v] += 1
    mp, mv = max(pl.values(), default=0), max(vl.values(), default=0)
    assert mp <= R < T4 and 3 * mv <= (n - 1) * R < 3 * T5                    # rules 4, 5; proof's bounds
    fs = {x + y for x, y in combinations(F, 2)}
    fd = {abs(x - y) for x, y in combinations(F, 2)}
    assert all(sum(e) in fs or max(e) - min(e) in fd for e in map(tuple, E))  # (T5)
    sys.stdout.flush()
    lab = ", ".join(f"{'sum' if t == 'R' else 'len'} {v}" for t, v in labels)
    print(f"{name} F({a},{b}) [{lab}] table={table}: L(a,b)={L} (T1,T4,T5={T1},{T4},{T5}); n={n} W={P['W']} "
          f"R={R} Delta={Delta}")
    print(f"    |C|={len(C)} additive 4-sets of C={nq}; single-label X-pairs={[P['single'][c] for c in labels]} "
          f"pads={[P['need'][c] for c in labels]}; max competing record load={max(rload.values())}")
    print(f"    run: {K} rule-4 'Yes' (label {K} first), 0 removals, {steps} steps; |E|={len(E)} = {len(want_X)} "
          f"(G[X]=F({a},{b})) + {len(want_pad)} pad K2s; edge-free 4-sets={len(free)} all inside X; "
          f"max pair load {mp} <= R={R} < T4, max vertex load {mv} <= (n-1)R/3 < T5", flush=True)
    print(f"{name} F({a},{b}) {table}: {time.time() - t0:.1f} s", file=sys.stderr, flush=True)


ROWS = [("INDUCED_B", 21, 23), ("INDUCED_B", 25, 27), ("INDUCED_B", 31, 41),
        ("INDUCED5", 21, 23), ("INDUCED5", 27, 29), ("INDUCED5", 33, 45)]
FINAL_ROWS = [("INDUCED_B", 21, 23), ("INDUCED5", 21, 23)]     # ~4 min each; the ordinary rows take seconds


def row(name, a, b):
    if name == "INDUCED_B":
        s, sums, lens = induced_b.realization(a, b)
        return s, [("R", sums[0]), ("R", sums[1]), ("T", lens[1]), ("T", lens[0])]
    s, lens = induced5.realization(a, b)
    return s, [("T", d) for d in lens]


if __name__ == "__main__":
    t0 = time.time()
    print("# INDUCED_TERM2 (t-cfe2458a53): separated construction at L(a,b), new pairs with a + b > 42")
    want = sys.argv[1:]
    for table, rows in (("ordinary", ROWS), ("final", FINAL_ROWS)):
        for name, a, b in rows:
            if want and f"{name}:{a},{b}:{table}" not in want:
                continue
            s, labels = row(name, a, b)
            run(name, a, b, s, labels, table)
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
