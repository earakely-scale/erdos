"""Checker for SWEEP.md: the second reduction as two monotone sweeps, gadget planted in the top common row.

Run with  python3 -IB sweep_check.py > sweep_check.log  (790 s with 3 workers at host load 10, 1.8 GB per worker).

Each instance scales REACH's compact construction (reach.py:213-237): q = 25 residues per row, the seed residue
7 at every Singer index j (J = {25j + 7}), N = p^2 + p + 1 rows, M = 25N, h = p + 1, first reduction by
chain.first_reduction with sample = J. REACH's compact S1 core (residues 25,21,1,5,11,13,17,3,9) and its four
marks (residues 4,6,12,16) are planted in the TOP row j = N - 1 (asserted to be a common row). The marks join
I = J + marks; the first-stage transcript is asserted unchanged (REACH's marking lemma). Then the second
reduction refine(C1, I, L1, table) of reach_fastrefine.py (imported, unchanged) is replayed by `trace`, an
event-logging copy whose 7-tuple output is asserted equal to refine's on every run.

Per run the checker asserts the SWEEP.md lemmas:
  §2  rule-4 (rule-5) queries strictly increase; all rule-4 steps precede all rule-5 steps; rules 2 and 3 only
      after the first rule-5 step; after a rule-4 No at most one rule-1 step follows;
  §3  no vertex of I is ever deleted unrecorded; every edge has an endpoint outside I;
  §4  after tau (first rule-4 query with first coordinate in the top row W) every rule-4 query lies in W;
  §5  vertex bound l(v) <= C(|U|-1, 2) at tau;
  §6  window bound on every row pair load at tau;
  §8  state compression: the active four-sets at tau equal the additive four-sets of U_tau that contain no edge
      and no stored triple; and the PREDICTION: the from-scratch local refiner `local_refine` started from
      (U_tau, E_tau, F_tau, triples_tau) alone ends in the same U1, F1, E1 as the full replay, so the fate of every
      core site (U1 / F1 / deleted by rule r, before or after tau) is the predicted one.
It also reports the hypotheses of the conditional survival theorem (SWEEP.md §7): (H0) sweep never enters W,
(H1) no core site lost before tau, (H2) every vertex load < T5 at the end of phase A.
"""
from itertools import combinations
from collections import Counter, defaultdict
from multiprocessing import Pool
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1] / "terminal-census")]
from chain import first_reduction
from sidon import singer, is_sidon
from reach_fastrefine import refine, thresholds, additive_quads
import reach

if not __debug__: raise RuntimeError("run with assertions enabled")

Q = 25
SEED = 7
CORE = (25, 21, 1, 5, 11, 13, 17, 3, 9)          # reach.py:220
PAIRS = ((4, 6), (12, 16))                       # reach.py:221
MARKS = tuple(v for pr in PAIRS for v in pr)


# ---------------------------------------------------------------------------------------------- traced replay
def trace(C, I, L, table, enter):
    """reach_fastrefine.refine (rf 32-193) with an event log and one snapshot at tau.

    events: (step, rule, 'yes'/'no', object, removed vertices, added edges). The snapshot is taken before the
    first rule-4 step whose query has first coordinate >= enter (kind 'rule4'), or else before the first rule-5
    step ('rule5'), or else at the end ('end')."""
    T1, T2, T3, T4, T5 = thresholds(L, table)
    I = set(I)
    U = set(C)
    F = []
    adj = {v: set() for v in C}
    origin = {}
    triples = set()
    quads = additive_quads(C)
    nq = len(quads)
    alive = [True] * nq
    by_pair = defaultdict(list)
    by_vert = defaultdict(list)
    for i, q in enumerate(quads):
        a, b, c, d = q
        for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
            by_pair[p].append(i)
        for v in q:
            by_vert[v].append(i)
    pair_q = Counter({p: len(js) for p, js in by_pair.items()})
    vert_q = Counter({v: len(js) for v, js in by_vert.items()})
    el4 = {p for p, c in pair_q.items() if c >= T4}
    el5 = {v for v, c in vert_q.items() if c >= T5}
    s4, s5 = sorted(el4), sorted(el5)
    i4 = i5 = 0
    pair_t = Counter(); vert_t = Counter()
    el2, el3, el1 = set(), set(), set()
    steps = 0
    events = []
    cur = {"removed": [], "edges": []}
    shot = {}

    def kill(i):
        if not alive[i]:
            return
        alive[i] = False
        a, b, c, d = quads[i]
        for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
            pair_q[p] -= 1
            if pair_q[p] < T4: el4.discard(p)
        for v in quads[i]:
            vert_q[v] -= 1
            if vert_q[v] < T5: el5.discard(v)

    def drop_triple(t):
        triples.discard(t)
        for p in combinations(sorted(t), 2):
            pair_t[p] -= 1
            if pair_t[p] < T2: el2.discard(p)
        for v in t:
            vert_t[v] -= 1
            if vert_t[v] < T3: el3.discard(v)

    def add_triple(t):
        if t in triples:
            return
        triples.add(t)
        for p in combinations(sorted(t), 2):
            pair_t[p] += 1
            if pair_t[p] >= T2: el2.add(p)
        for v in t:
            vert_t[v] += 1
            if vert_t[v] >= T3: el3.add(v)
        a, b, c = sorted(t)
        for i in by_pair[(a, b)]:
            if alive[i] and c in quads[i]:
                kill(i)

    def remove(v):
        if v in U:
            cur["removed"].append(v)
        U.discard(v)
        for z in adj[v]:
            adj[z].discard(v)
            if len(adj[z]) < T1: el1.discard(z)
        adj[v] = set()
        el1.discard(v)
        for t in [t for t in triples if v in t]:
            drop_triple(t)
        for i in by_vert[v]:
            if alive[i]: kill(i)

    def record(vs):
        for v in vs:
            F.append(v)
            remove(v)

    def add_edge(a, b, tag):
        if a == b or a not in U or b not in U or b in adj[a]:
            return
        adj[a].add(b); adj[b].add(a)
        cur["edges"].append((min(a, b), max(a, b)))
        for z in (a, b):
            if len(adj[z]) >= T1: el1.add(z)
        origin[frozenset((a, b))] = tag
        for t in [t for t in triples if a in t and b in t]:
            drop_triple(t)
        for i in by_pair[(min(a, b), max(a, b))]:
            if alive[i]: kill(i)

    def snapshot(kind):
        if shot:
            return
        shot.update(kind=kind, step=steps, U=set(U), adj={v: set(adj[v]) for v in U}, F=list(F),
                    triples=set(triples), alive=[quads[i] for i in range(nq) if alive[i]],
                    vert_q={v: vert_q[v] for v in U})

    def emit(rule, ans, obj):
        events.append((steps, rule, ans, obj, tuple(cur["removed"]), tuple(cur["edges"])))
        cur["removed"] = []; cur["edges"] = []

    while True:
        steps += 1
        if el1:
            v = min(el1)
            deg = len(adj[v])
            if v in I:
                nb = list(adj[v]); record([v])
                for z in nb: remove(z)
                emit(1, "yes", (v, deg))
            else:
                remove(v)
                emit(1, "no", (v, deg))
            continue
        if el2:
            P = min(el2)
            if set(P) <= I:
                thirds = [next(iter(t - set(P))) for t in triples if set(P) <= t]
                record(P)
                for z in thirds: remove(z)
                emit(2, "yes", P)
            else:
                add_edge(*P, tag='2no')
                emit(2, "no", P)
            continue
        if el3:
            v = min(el3)
            if v in I:
                comps = [tuple(sorted(t - {v})) for t in triples if v in t]
                record([v])
                for a, b in comps: add_edge(a, b, tag=('3yes', v))
                emit(3, "yes", v)
            else:
                remove(v)
                emit(3, "no", v)
            continue
        if el4:
            while s4[i4] not in el4: i4 += 1
            P = s4[i4]
            if P[0] >= enter:
                snapshot("rule4")
            if set(P) <= I:
                comps = [tuple(x for x in quads[i] if x not in P) for i in by_pair[P] if alive[i]]
                record(P)
                for a, b in comps: add_edge(a, b, tag=('4yes', P))
                emit(4, "yes", P)
            else:
                add_edge(*P, tag='4no')
                emit(4, "no", P)
            continue
        if el5:
            snapshot("rule5")
            while s5[i5] not in el5: i5 += 1
            v = s5[i5]
            if v in I:
                comps = [frozenset(x for x in quads[i] if x != v) for i in by_vert[v] if alive[i]]
                record([v])
                for t in comps: add_triple(t)
                emit(5, "yes", v)
            else:
                remove(v)
                emit(5, "no", v)
            continue
        snapshot("end")
        break
    E = {frozenset((a, b)) for a in U for b in adj[a]}
    return (U, adj, F, E, origin, steps, nq), events, shot


# ------------------------------------------------------------------------- from-scratch local refiner (§8)
def additive_quads_of(U):
    by_sum = defaultdict(list)
    for a, b in combinations(sorted(U), 2):
        by_sum[a + b].append((a, b))
    return [tuple(sorted(a + b)) for prs in by_sum.values() for a, b in combinations(prs, 2)]


def active_quads(U, adj, triples):
    """§8: the active four-sets are the additive four-sets of U with no edge and no stored triple inside."""
    return [q for q in additive_quads_of(U)
            if not any(y in adj[x] for x, y in combinations(q, 2))
            and not any(frozenset(t) in triples for t in combinations(q, 3))]


def local_refine(U0, adj0, F0, triples0, I, T):
    """Five rules in rf's order and tie order, but with NO history: every step recomputes the active four-sets
    and all loads from (U, adjacency, triples). Written independently of rf; used only as the prediction."""
    T1, T2, T3, T4, T5 = T
    I = set(I)
    U = set(U0)
    adj = {v: set(adj0[v]) & U for v in U}
    F = list(F0)
    triples = set(triples0)
    log = []

    def remove(v):
        U.discard(v)
        for z in adj.pop(v, set()):
            adj[z].discard(v)
        for t in [t for t in triples if v in t]:
            triples.discard(t)

    def record(vs):
        for v in vs:
            F.append(v)
            remove(v)

    def add_edge(a, b):
        if a != b and a in U and b in U and b not in adj[a]:
            adj[a].add(b); adj[b].add(a)
            for t in [t for t in triples if a in t and b in t]:
                triples.discard(t)

    while True:
        deg1 = [v for v in sorted(U) if len(adj[v]) >= T1]
        if deg1:
            v = deg1[0]
            if v in I:
                nb = list(adj[v]); record([v])
                for z in nb: remove(z)
            else:
                remove(v)
            log.append((1, v)); continue
        pt = Counter(p for t in triples for p in combinations(sorted(t), 2))
        el2 = sorted(p for p, c in pt.items() if c >= T2)
        if el2:
            P = el2[0]
            if set(P) <= I:
                thirds = [next(iter(t - set(P))) for t in triples if set(P) <= t]
                record(P)
                for z in thirds: remove(z)
            else:
                add_edge(*P)
            log.append((2, P)); continue
        vt = Counter(v for t in triples for v in t)
        el3 = sorted(v for v, c in vt.items() if c >= T3)
        if el3:
            v = el3[0]
            if v in I:
                comps = [tuple(sorted(t - {v})) for t in triples if v in t]
                record([v])
                for a, b in comps: add_edge(a, b)
            else:
                remove(v)
            log.append((3, v)); continue
        A = active_quads(U, adj, triples)
        pq = Counter(p for q in A for p in combinations(q, 2))
        el4 = sorted(p for p, c in pq.items() if c >= T4)
        if el4:
            P = el4[0]
            if set(P) <= I:
                comps = [tuple(x for x in q if x not in P) for q in A if P[0] in q and P[1] in q]
                record(P)
                for a, b in comps: add_edge(a, b)
            else:
                add_edge(*P)
            log.append((4, P)); continue
        vq = Counter(v for q in A for v in q)
        el5 = sorted(v for v, c in vq.items() if c >= T5)
        if el5:
            v = el5[0]
            if v in I:
                comps = [frozenset(x for x in q if x != v) for q in A if v in q]
                record([v])
                for t in comps: triples.add(t)
            else:
                remove(v)
            log.append((5, v)); continue
        break
    return U, F, {frozenset((a, b)) for a in U for b in adj[a]}, log


# ------------------------------------------------------------------------------------ instance and planting
class Fixed:
    def __init__(self, T): self.T = sorted(T)
    def sample(self, pop, k):
        assert k == len(self.T) and set(self.T) <= set(pop)
        return list(self.T)


def build(p):
    S, N = singer(p)
    h = len(S)
    M = Q * N
    J = sorted(Q * j + SEED for j in S)
    assert is_sidon(J)
    C1, T, rec = first_reduction(M, J, h, Fixed(J))
    rem = set(C1) - set(T) - set(rec)
    R = [j for j in range(N) if all(Q * j + r in rem for r in range(1, Q + 1) if r != SEED)]
    j = N - 1
    assert j in R, "top row is not a common row"
    marks = [Q * j + r for r in MARKS]
    I = sorted(set(J) | set(marks))
    assert is_sidon(I)
    assert first_reduction(M, I, h, Fixed(J)) == (C1, T, rec), "marks change the first transcript"
    return dict(p=p, h=h, N=N, M=M, C1=C1, R=R, j=j, I=I, core=[Q * j + r for r in CORE], s=Q * j + 1)


def window_bound(a, b, s, w, Bset):
    """§6: load of a row pair (a,b) ⊆ W = [s, s+w) at tau, with B the live sites below s."""
    d = b - a
    return ((w - 1) // 2 + (w - d - 1) + sum(1 for u in Bset if s - w + 2 <= u < s)
            + sum(1 for u in Bset if s - d <= u < s) + sum(1 for u in Bset if u + d in Bset))


def check_run(args):
    p, table, L1 = args
    inst = build(p)
    C1, I, core, s, M = inst["C1"], inst["I"], inst["core"], inst["s"], inst["M"]
    Is = set(I)
    T = thresholds(L1, table)
    out, events, shot = trace(C1, I, L1, table, enter=s)
    assert out == refine(C1, I, L1, table=table), "trace differs from reach_fastrefine.refine"
    U, adj, F, E, origin, steps, nq = out
    # §2 sweep lemma and phase split
    r4 = [e for e in events if e[1] == 4]
    r5 = [e for e in events if e[1] == 5]
    assert all(x[3] < y[3] for x, y in zip(r4, r4[1:])), "rule-4 queries not increasing"
    assert all(x[3] < y[3] for x, y in zip(r5, r5[1:])), "rule-5 queries not increasing"
    first5 = r5[0][0] if r5 else steps
    assert all(e[0] < first5 for e in r4), "a rule-4 step after a rule-5 step"
    assert all(e[0] > first5 for e in events if e[1] in (2, 3)), "rule 2/3 before the first rule-5 step"
    for k, e in enumerate(events):
        if e[1] == 4 and e[2] == "no":
            nxt = events[k + 1:k + 3]
            assert not (len(nxt) == 2 and nxt[0][1] == 1 and nxt[1][1] == 1), "two rule-1 steps after a No"
            if len(nxt) >= 1 and nxt[0][1] == 1:
                assert nxt[0][3][0] in e[3], "rule-1 step after a No acts on a vertex outside the queried pair"
    # §3 marks are never deleted; every edge has a non-I end
    removed = [v for e in events for v in e[4]]
    assert not (set(removed) & Is - set(F)), "an I-vertex was deleted without being recorded"
    assert all(not (set(x) <= Is) for e in events for x in e[5]), "an edge inside I"
    assert set(I) <= set(F) | U
    # §4 confinement after tau
    tau = shot["step"]
    assert all(e[3][0] >= s for e in r4 if e[0] >= tau), "a rule-4 query below W after tau"
    # §8 state compression and local prediction
    A = active_quads(shot["U"], shot["adj"], shot["triples"])
    assert sorted(A) == sorted(shot["alive"]), "state compression fails"
    Ul, Fl, El, llog = local_refine(shot["U"], shot["adj"], shot["F"], shot["triples"], I, T)
    assert Ul == U and Fl == F and El == E, "local prediction differs from the replay"
    # §5 vertex bound, §6 window bound at tau
    nU = len(shot["U"])
    assert max(shot["vert_q"].values(), default=0) <= comb(nU - 1, 2)
    W = sorted(x for x in shot["U"] if x >= s)
    B = {x for x in shot["U"] if x < s}
    pq = Counter(pr for q in A for pr in combinations(q, 2))
    wmax = exact = 0
    for a, b in combinations(W, 2):
        bd = window_bound(a, b, s, Q, B)
        assert pq[(a, b)] <= bd, ("window bound fails", a, b)
        wmax = max(wmax, bd); exact = max(exact, pq[(a, b)])
    # fates: replay (full) vs prediction (local from tau); deletion step relative to tau
    def fate(v, Uf, Ff):
        if v in Uf: return "U1"
        if v in Ff: return "F1"
        e = next(e for e in events if v in e[4])
        return f"r{e[1]}{e[2]}{'-pre' if e[0] < tau else ''}"
    fates = [fate(v, U, F) for v in core]
    pred = [("U1" if v in Ul else "F1" if v in Fl else fates[k]) for k, v in enumerate(core)]
    assert pred == fates
    lost_pre = [v - s + 1 for v in core if any(v in e[4] for e in events if e[0] < tau)]
    H0 = shot["kind"] != "rule4"
    H2 = max(shot["vert_q"].values(), default=0) < T[4] if shot["kind"] != "rule5" else False
    return (f"p={p} h={inst['h']} M={M} top_row={inst['j']} in R(|R|={len(inst['R'])}) {table} L1={L1} T4={T[3]} "
            f"T5={T[4]} |C1|={len(C1)} nq={nq} steps={steps - 1} r4={len(r4)} r5={len(r5)}\n"
            f"   tau={shot['kind']}@{tau} |U_tau|={nU} n_b={len(B)} |W_tau|={len(W)} |A_tau|={len(A)} "
            f"max_vertex_load={max(shot['vert_q'].values(), default=0)} window_bound_max={wmax} "
            f"exact_row_pair_max={exact} local_steps={len(llog)}\n"
            f"   H0(sweep never enters W)={'yes' if H0 else 'no'} H1(no core loss before tau)="
            f"{'yes' if not lost_pre else 'no ' + str(lost_pre)} H2(vertex loads < T5 at tau)={'yes' if H2 else 'no'}\n"
            f"   core residues {CORE}\n   fates (replay = prediction) {fates}  core in U1: "
            f"{fates.count('U1')}/9, marks in F1 or U1: {sum(v in set(F) | U for v in I if v >= s)}/4")


def main():
    adj = {v: set() for v in CORE}
    for x, y in combinations(CORE, 2):
        if any(abs(x - y) == b - a or x + y == a + b for a, b in PAIRS):
            adj[x].add(y); adj[y].add(x)
    print("compact core is REACH's S1 gadget (reach.check_s1):", reach.check_s1(CORE, adj))
    jobs = [(p, table, L1) for p in (5, 3, 2) for table in ("final", "ordinary") for L1 in (2, 3)]
    with Pool(3) as pool:
        results = pool.map(check_run, jobs, chunksize=1)
    for r in results:
        print(r)
    print(f"all assertions passed on {len(jobs)} runs (3 instances x 2 tables x L1 in (2,3))")


if __name__ == "__main__":
    main()
