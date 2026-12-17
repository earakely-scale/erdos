"""Incremental implementation of refine_sim.refine (upper-marginal-sharp/terminal): the paper's lexicographic five-rule
refinement with ordinary thresholds L, L, L^2, L^2, L^3, answers given by a Sidon target I.

Same rules, same tie order (smallest vertex / lexicographically smallest sorted pair), same batch semantics.  The speed-up
uses that a quadruple's activity is monotone: a quadruple stops being active when one of its vertices is removed, an edge
inside it is added or a triple inside it is stored, and none of these is undone while it stays inside U (edges and triples
are only dropped together with a vertex, or a triple together with a new edge inside it).  So the active quadruples and
their pair / vertex counts are kept incrementally.  `validate.py` checks that the output (F in order, U, the edge set and
every edge's origin tag) equals refine_sim.refine's on random hosts."""
import itertools
from collections import Counter, defaultdict
if not __debug__: raise RuntimeError("run with assertions enabled")


def additive_quads(C):
    by_sum = defaultdict(list)
    for a, b in itertools.combinations(sorted(C), 2):
        by_sum[a + b].append((a, b))
    out = []
    for prs in by_sum.values():
        for (a, b), (c, d) in itertools.combinations(prs, 2):
            out.append(tuple(sorted((a, b, c, d))))
    return out


def refine(C, I, L, check=True):
    I = set(I)
    U = set(C)
    F = []
    adj = {v: set() for v in C}
    origin = {}
    triples = set()                     # frozensets
    quads = additive_quads(C)
    nq = len(quads)
    alive = [True] * nq
    by_pair = defaultdict(list)
    by_vert = defaultdict(list)
    for i, q in enumerate(quads):
        a, b, c, d = q                  # sorted, distinct; pairs in itertools.combinations order
        for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
            by_pair[p].append(i)
        for v in q:
            by_vert[v].append(i)
    pair_q = Counter({p: len(js) for p, js in by_pair.items()})
    vert_q = Counter({v: len(js) for v, js in by_vert.items()})
    T2, T3, T4, T5 = L, L * L, L * L, L ** 3
    el4 = {p for p, c in pair_q.items() if c >= T4}
    el5 = {v for v, c in vert_q.items() if c >= T5}
    # el4 and el5 only shrink (counts of active quadruples never rise), so their minimum is the first entry of the
    # sorted initial set that is still eligible; s4[:i4] and s5[:i5] have left the sets for good.
    s4, s5 = sorted(el4), sorted(el5)
    i4 = i5 = 0
    pair_t = Counter(); vert_t = Counter()
    el2, el3, el1 = set(), set(), set()
    steps = 0

    def kill(i):
        if not alive[i]:
            return
        alive[i] = False
        q = quads[i]
        a, b, c, d = q
        for p in ((a, b), (a, c), (a, d), (b, c), (b, d), (c, d)):
            pair_q[p] -= 1
            if pair_q[p] < T4: el4.discard(p)
        for v in q:
            vert_q[v] -= 1
            if vert_q[v] < T5: el5.discard(v)

    def drop_triple(t):
        triples.discard(t)
        for p in itertools.combinations(sorted(t), 2):
            pair_t[p] -= 1
            if pair_t[p] < T2: el2.discard(p)
        for v in t:
            vert_t[v] -= 1
            if vert_t[v] < T3: el3.discard(v)

    def add_triple(t):
        if t in triples:
            return
        triples.add(t)
        for p in itertools.combinations(sorted(t), 2):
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
        U.discard(v)
        for z in adj[v]:
            adj[z].discard(v)
            if len(adj[z]) < L: el1.discard(z)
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
        for z in (a, b):
            if len(adj[z]) >= L: el1.add(z)
        origin[frozenset((a, b))] = tag
        for t in [t for t in triples if a in t and b in t]:
            drop_triple(t)
        for i in by_pair[(min(a, b), max(a, b))]:
            if alive[i]: kill(i)

    while True:
        steps += 1
        if el1:
            v = min(el1)
            if v in I:
                nb = list(adj[v]); record([v])
                for z in nb: remove(z)
            else:
                remove(v)
            continue
        if el2:
            P = min(el2)
            if set(P) <= I:
                thirds = [next(iter(t - set(P))) for t in triples if set(P) <= t]
                record(P)
                for z in thirds: remove(z)
            else:
                add_edge(*P, tag='2no')
            continue
        if el3:
            v = min(el3)
            if v in I:
                comps = [tuple(sorted(t - {v})) for t in triples if v in t]
                record([v])
                for a, b in comps: add_edge(a, b, tag=('3yes', v))
            else:
                remove(v)
            continue
        if el4:
            while s4[i4] not in el4: i4 += 1
            P = s4[i4]
            if set(P) <= I:
                comps = [tuple(x for x in quads[i] if x not in P) for i in by_pair[P] if alive[i]]
                record(P)
                for a, b in comps: add_edge(a, b, tag=('4yes', P))
            else:
                add_edge(*P, tag='4no')
            continue
        if el5:
            while s5[i5] not in el5: i5 += 1
            v = s5[i5]
            if v in I:
                comps = [frozenset(x for x in quads[i] if x != v) for i in by_vert[v] if alive[i]]
                record([v])
                for t in comps: add_triple(t)
            else:
                remove(v)
            continue
        break
    E = {frozenset((a, b)) for a in U for b in adj[a]}
    if check:
        assert I <= set(F) | U
        IU = I & U
        assert not any(b in adj[a] for a in IU for b in IU), "I ∩ U not independent"
        assert not any(t <= IU for t in triples), "I ∩ U contains a forbidden triple"
        assert max((len(adj[v]) for v in U), default=0) < L
        Fs = set(F)
        sums = {a + b for a, b in itertools.combinations(Fs, 2)}
        diffs = {abs(a - b) for a, b in itertools.combinations(Fs, 2)}
        for e in E:
            tag = origin[e]
            a, b = sorted(e)
            if tag not in ('2no', '4no'):
                assert a + b in sums or b - a in diffs, ("(T5) fails", e, tag)
    return U, adj, F, E, origin, steps, nq
