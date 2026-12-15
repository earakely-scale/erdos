"""Erdős #530 (C_max) attack B, terminal/NOTES.md §5: an exact run of the five-rule refinement on small hosts and a census
of the terminal graphs it outputs.

The rules are those of upper-canonical-deletion §1 at a small integer level L, with lexicographic query order:
  1 vertex of degree >= L          No: remove v           Yes: record v, remove its graph neighbours
  2 pair in >= L forbidden triples No: add P to G         Yes: record P, remove the third vertex of each such triple
  3 vertex in >= L^2 triples       No: remove v           Yes: record v, add the complementary pairs to G
  4 pair in >= L^2 active quads    No: add P to G         Yes: record P, add the complementary pairs to G
  5 vertex in >= L^3 active quads  No: remove v           Yes: record v, add the complementary triples to the triple family
A query is answered by the target I (a Sidon subset of C): yes iff the queried vertex or pair lies in I.
Checked at the end:
  - the invariants: I is contained in F ∪ U, and I ∩ U is independent and contains no forbidden triple;
  - termination: no rule is eligible, so the maximum degree is < L;
  - (T5): every final edge came from a 'No' of rule 2 or 4, or is a record pair with sum in F+F or |difference| in F−F.
The census runs each host at L = 3, 4, 5, 6 for the empty target and --targets greedy Sidon targets, and reports per
(host, L): distinct terminal graphs, maximum degree, the runs with an induced C4/C5/C6/C7/C9, claw K_{1,3}, 5-wheel W5 or
C7bar and the total number of induced copies, the imperfect graphs (exact: some clique-cutset atom has an odd hole or odd
antihole of any length, or is C5/C7), the graphs with a listed obstruction (an induced C5/C7/C9 or C7bar), the graphs outside
cmax's class 𝒢 (a clique-cutset atom that is not perfect, C5 or C7; exact), and the graphs with a K4 minor (exact
series-parallel reduction).
Run: python3 refine_sim.py [--quick] [--targets K] [--seed S]   (standard library only; exits 1 on any failed check)."""
import argparse, itertools, multiprocessing, random, sys
from collections import Counter
from fractions import Fraction
if not __debug__: raise RuntimeError("run with assertions enabled")


def additive_quads(C):
    by_sum = {}
    for a, b in itertools.combinations(sorted(C), 2):
        by_sum.setdefault(a + b, []).append((a, b))
    out = []
    for prs in by_sum.values():
        for (a, b), (c, d) in itertools.combinations(prs, 2):
            out.append(frozenset((a, b, c, d)))
    return out


def refine(C, I, L):
    I = set(I)
    U = set(C)
    F = []
    adj = {v: set() for v in C}
    origin = {}                      # frozenset edge -> rule tag of its insertion
    triples = set()
    quads = additive_quads(C)
    steps = 0

    def remove(v):
        U.discard(v)
        for z in adj[v]:
            adj[z].discard(v)
        adj[v] = set()
        for t in [t for t in triples if v in t]:
            triples.discard(t)

    def record(vs):
        for v in vs:
            F.append(v)
            remove(v)

    def add_edge(a, b, tag):
        if a == b or a not in U or b not in U or b in adj[a]:
            return
        adj[a].add(b); adj[b].add(a)
        origin[frozenset((a, b))] = tag
        for t in [t for t in triples if a in t and b in t]:
            triples.discard(t)

    def active(q):
        if not q <= U:
            return False
        if any(b in adj[a] for a, b in itertools.combinations(q, 2)):
            return False
        return not any(frozenset(t) in triples for t in itertools.combinations(q, 3))

    while True:
        steps += 1
        deg = {v: len(adj[v]) for v in U}
        r1 = sorted(v for v in U if deg[v] >= L)
        if r1:
            v = r1[0]
            if v in I:
                nb = list(adj[v]); record([v])
                for z in nb: remove(z)
            else:
                remove(v)
            continue
        pair_t = Counter(); vert_t = Counter()
        for t in triples:
            for p in itertools.combinations(sorted(t), 2): pair_t[p] += 1
            for v in t: vert_t[v] += 1
        r2 = sorted(p for p, c in pair_t.items() if c >= L)
        if r2:
            P = r2[0]
            if set(P) <= I:
                thirds = [next(iter(t - set(P))) for t in triples if set(P) <= t]
                record(P)
                for z in thirds: remove(z)
            else:
                add_edge(*P, tag='2no')
            continue
        r3 = sorted(v for v, c in vert_t.items() if c >= L * L)
        if r3:
            v = r3[0]
            if v in I:
                comps = [tuple(sorted(t - {v})) for t in triples if v in t]
                record([v])
                for a, b in comps: add_edge(a, b, tag=('3yes', v))
            else:
                remove(v)
            continue
        act = [q for q in quads if active(q)]
        pair_q = Counter(); vert_q = Counter()
        for q in act:
            for p in itertools.combinations(sorted(q), 2): pair_q[p] += 1
            for v in q: vert_q[v] += 1
        r4 = sorted(p for p, c in pair_q.items() if c >= L * L)
        if r4:
            P = r4[0]
            if set(P) <= I:
                comps = [tuple(sorted(q - set(P))) for q in act if set(P) <= q]
                record(P)
                for a, b in comps: add_edge(a, b, tag=('4yes', P))
            else:
                add_edge(*P, tag='4no')
            continue
        r5 = sorted(v for v, c in vert_q.items() if c >= L ** 3)
        if r5:
            v = r5[0]
            if v in I:
                comps = [q - {v} for q in act if v in q]
                record([v])
                for t in comps: triples.add(frozenset(t))   # active => the triple has no edge
            else:
                remove(v)
            continue
        break
    # invariants and termination
    assert I <= set(F) | U
    IU = I & U
    assert not any(b in adj[a] for a in IU for b in IU), "I ∩ U not independent"
    assert not any(t <= IU for t in triples), "I ∩ U contains a forbidden triple"
    assert max((len(adj[v]) for v in U), default=0) < L
    E = {frozenset((a, b)) for a in U for b in adj[a]}
    Fs = set(F)
    sums = {a + b for a, b in itertools.combinations(Fs, 2)}
    diffs = {abs(a - b) for a, b in itertools.combinations(Fs, 2)}
    tags = Counter()
    for e in E:
        tag = origin[e]
        a, b = sorted(e)
        if tag in ('2no', '4no'):
            tags[tag] += 1
        else:
            kind = 'sum' if a + b in sums else ('diff' if b - a in diffs else None)
            assert kind is not None, ("(T5) fails", e, tag)
            tags[f"{tag[0]}-{kind}"] += 1
    return U, adj, F, E, tags, steps, len(quads), origin


def chordless_cycles(U, adj, k):
    """induced cycles of length k (each counted once)"""
    found = set()
    for s in U:
        stack = [(s, [s])]
        while stack:
            v, path = stack.pop()
            if len(path) == k:
                if s in adj[v]:
                    vs = path
                    ok = all((vs[j] in adj[vs[i]]) == ((j - i) % k in (1, k - 1))
                             for i in range(k) for j in range(i + 1, k))
                    if ok: found.add(frozenset(vs))
                continue
            for z in adj[v]:
                if z > s and z not in path:
                    stack.append((z, path + [z]))
    return found


def odd_antiholes(U, adj, k):
    """induced complements of C_k, k odd >= 7, inside the (degree-bounded) graph: brute force over k-sets of
    vertices whose degree is >= k-3; feasible only for small degree pools"""
    pool = [v for v in U if len(adj[v]) >= k - 3]
    cnt = 0
    for S in itertools.combinations(sorted(pool), k):
        Ss = set(S)
        if any(len(adj[v] & Ss) != k - 3 for v in S): continue
        comp = {v: Ss - adj[v] - {v} for v in S}          # complement is 2-regular; check it is one k-cycle
        start = S[0]; prev, cur, n = None, start, 0
        while True:
            nxt = [z for z in comp[cur] if z != prev]
            prev, cur, n = cur, nxt[0], n + 1
            if cur == start: break
        if n == k: cnt += 1
    return cnt


def claws(U, adj):
    c = 0
    for v in U:
        for a, b, d in itertools.combinations(sorted(adj[v]), 3):
            if b not in adj[a] and d not in adj[a] and d not in adj[b]:
                c += 1
    return c


def components(U, adj):
    seen, comps = set(), []
    for s in sorted(U):
        if s in seen: continue
        comp, stack = [], [s]
        seen.add(s)
        while stack:
            v = stack.pop(); comp.append(v)
            for z in adj[v]:
                if z not in seen: seen.add(z); stack.append(z)
        comps.append(comp)
    return comps


def cliques(A, adj):
    """all nonempty cliques of G[A], smallest first"""
    A = sorted(A); out = []
    def ext(K, cand):
        for i, v in enumerate(cand):
            K2 = K + [v]; out.append(K2)
            ext(K2, [z for z in cand[i + 1:] if z in adj[v]])
    ext([], A)
    return sorted(out, key=len)


def atoms(A, adj):
    """decompose G[A] (connected) along clique cutsets into atoms"""
    A = set(A)
    for K in cliques(A, adj):
        rest = A - set(K)
        if not rest: continue
        sub = {v: adj[v] & rest for v in rest}
        comps = components(rest, sub)
        if len(comps) > 1:
            res = []
            for c in comps: res += atoms(set(c) | set(K), adj)
            return res
    return [A]


def atom_ok(A, adj):
    """True if G[A] is perfect, or is C5 or C7 (cmax Corollary 3's building blocks)"""
    sub = {v: adj[v] & A for v in A}
    degs = sorted(len(sub[v]) for v in A)
    if len(A) in (5, 7) and degs == [2] * len(A) and len(components(A, sub)) == 1:
        return 'C%d' % len(A)
    for k in range(5, len(A) + 1, 2):
        if chordless_cycles(A, sub, k): return False
    for k in range(7, len(A) + 1, 2):
        if odd_antiholes(A, sub, k): return False
    return 'perfect'


def in_class_G(U, adj):
    """every component decomposes along clique cutsets into perfect atoms, C5 and C7 => G in cmax's class 𝒢"""
    kinds, bad = Counter(), []
    for comp in components(U, adj):
        for A in atoms(comp, adj):
            k = atom_ok(A, adj)
            if k: kinds[k] += 1
            else: bad.append(sorted(A))
    return kinds, bad


def greedy_sidon(C, rng):
    order = list(C); rng.shuffle(order)
    S, sums = [], set()
    for x in order:
        new = {x + y for y in S} | {2 * x}
        if new & sums or len(new) != len(S) + 1: continue
        S.append(x); sums |= new
    return S


def wheels5(U, adj):
    """induced 5-wheels W5 = C5 + hub (hub adjacent to all five rim vertices, rim an induced C5)"""
    cnt = 0
    for v in U:
        if len(adj[v]) < 5: continue
        for R in itertools.combinations(sorted(adj[v]), 5):
            Rs = set(R)
            if all(len(adj[x] & Rs) == 2 for x in R):
                sub = {x: adj[x] & Rs for x in R}
                if len(components(Rs, sub)) == 1: cnt += 1
    return cnt


def antiholes7(U, adj):
    """induced complements of C7 (4-regular on 7 vertices, complement one 7-cycle); a C7bar has diameter 2, so
    each copy is found from its least vertex v as v + 4 neighbours + 2 vertices at distance 2"""
    found = set()
    for v in U:
        if len(adj[v]) < 4: continue
        N1 = sorted(z for z in adj[v] if z > v)
        N2 = sorted({y for z in adj[v] for y in adj[z] if y > v and y not in adj[v] and y != v})
        for A in itertools.combinations(N1, 4):
            for B in itertools.combinations(N2, 2):
                S = (v,) + A + B
                Ss = set(S)
                if any(len(adj[x] & Ss) != 4 for x in S): continue
                comp = {x: Ss - adj[x] - {x} for x in S}
                prev, cur, n = None, v, 0
                while True:
                    nxt = [z for z in comp[cur] if z != prev]
                    prev, cur, n = cur, nxt[0], n + 1
                    if cur == v: break
                if n == 7: found.add(frozenset(S))
    return len(found)


def k4_minor_free(U, adj):
    """series-parallel reduction: delete vertices of degree <= 1 and suppress degree-2 vertices (u-v-w -> u-w,
    parallel edges merged). A simple graph has no K4 minor iff this empties it (Dirac/Duffin: min degree >= 3
    forces a K4 minor, and both operations preserve having / not having one)."""
    H = {v: set(adj[v]) & set(U) for v in U}
    changed = True
    while changed:
        changed = False
        for v in list(H):
            if v not in H or len(H[v]) > 2: continue
            nb = list(H[v])
            for z in nb: H[z].discard(v)
            del H[v]
            if len(nb) == 2:
                a, b = nb; H[a].add(b); H[b].add(a)
            changed = True
    return not H


PATTERNS = ('C4', 'C5', 'C6', 'C7', 'C9', 'claw', 'W5', 'C7bar')


def census(U, adj):
    out = {f'C{k}': len(chordless_cycles(U, adj, k)) for k in (4, 5, 6, 7, 9)}
    out['claw'] = claws(U, adj)
    out['W5'] = wheels5(U, adj)
    out['C7bar'] = antiholes7(U, adj)
    return out


def describe_hole(U, adj, origin, I, k):
    cyc = sorted(chordless_cycles(U, adj, k), key=sorted)
    if not cyc: return None
    vs = sorted(cyc[0]); order = [vs[0]]
    while len(order) < k:
        order.append(min(z for z in adj[order[-1]] if z in cyc[0] and z not in order))
    desc = []
    for i in range(k):
        a, b = order[i], order[(i + 1) % k]
        t = origin[frozenset((a, b))]
        desc.append(f"{a}-{b}:{t if isinstance(t, str) else t[0] + ' via ' + str(t[1])}")
    return ", ".join(desc) + f"; I ∩ hole = {sorted(set(I) & cyc[0])}"


def run_host(name, C, span, L, targets):
    """run the refinement for every target; return aggregated census counts"""
    agg = Counter(); occ = Counter(); tags = Counter(); graphs = set(); examples = {}
    notG = 0; maxdeg = 0; imperfect = 0; listed = 0; notSP = 0
    for I in targets:
        U, adj, F, E, tg, steps, nq, origin = refine(C, I, L)
        graphs.add((frozenset(U), frozenset(E)))
        cen = census(U, adj)
        for k, v in cen.items():
            agg[k] += v; occ[k] += v > 0
        tags.update(tg)
        maxdeg = max(maxdeg, max((len(adj[v]) for v in U), default=0))
        kinds, bad = in_class_G(U, adj)
        notG += bool(bad)
        notSP += not k4_minor_free(U, adj)
        for A in bad:
            if len(examples.get('bad', [])) < 2:
                As = set(A); sub = {v: adj[v] & As for v in As}
                holes = {k: len(chordless_cycles(As, sub, k)) for k in (5, 7, 9) if k <= len(As)}
                ne = sum(len(sub[v]) for v in As) // 2
                examples.setdefault('bad', []).append(
                    f"{len(As)} vertices, {ne} edges, degrees {sorted(Counter(len(sub[v]) for v in As).items())}, "
                    f"induced odd holes {holes}, C7bar {antiholes7(As, sub)} (target I = {sorted(I)})")
        # exact: G is perfect iff every clique-cutset atom is; atom_ok searches all odd holes and antiholes
        imp_run = bool(bad or kinds['C5'] or kinds['C7'])
        lst_run = bool(any(cen[f'C{k}'] for k in (5, 7, 9)) or cen['C7bar'])
        assert imp_run or not lst_run   # a listed obstruction is an imperfection
        imperfect += imp_run; listed += lst_run
        for k in (5, 7):
            if cen[f'C{k}'] and f'C{k}' not in examples:
                examples[f'C{k}'] = (sorted(I), describe_hole(U, adj, origin, I, k))
    q = Fraction(len(C), span)
    print(f"{name} (n = {len(C)}, q = n/span = {q}), L = {L}: {len(targets)} targets, "
          f"{len(graphs)} distinct terminal graphs, max degree {maxdeg}")
    print("   runs with an induced copy / total induced copies: " +
          ", ".join(f"{p} {occ[p]}/{agg[p]}" for p in PATTERNS))
    print(f"   imperfect terminal graphs (any odd hole or odd antihole, exact): {imperfect}; "
          f"with a listed obstruction (induced C5/C7/C9 or C7bar): {listed}; terminal graphs outside 𝒢 "
          f"(clique-cutset atoms not perfect, C5 or C7): {notG}; with a K4 minor (not series-parallel): {notSP}")
    print(f"   edge origins {dict(sorted(tags.items()))}")
    for k in ('C5', 'C7'):
        if k in examples:
            I, d = examples[k]
            print(f"   example induced {k} (target I = {I}): {d}")
    for d in examples.get('bad', []):
        print(f"   atom outside 𝒢: {d}")
    return occ, agg, notG, imperfect, listed, notSP


def host_job(job):
    """one host at every level; returns the printed text and the counts (run in a worker process)"""
    import io, contextlib
    name, C, span, Ls, targets = job
    buf = io.StringIO(); per_L = []
    with contextlib.redirect_stdout(buf):
        for L in Ls:
            occ, agg, notG, imp, lst, nsp = run_host(name, C, span, L, targets)
            per_L.append((occ, agg, notG, imp, lst, nsp, len(targets)))
    return buf.getvalue(), per_L


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--quick', action='store_true', help='two small hosts, L = 3, 4, five targets each')
    ap.add_argument('--seed', type=int, default=530)
    ap.add_argument('--jobs', type=int, default=5, help='worker processes (one host each)')
    ap.add_argument('--targets', type=int, default=6, help='greedy Sidon targets per host (plus the empty target)')
    a = ap.parse_args()
    if a.targets < 0: ap.error('--targets must be >= 0')
    rng = random.Random(a.seed)
    hosts = []
    for n, span in ((40, 80), (60, 150), (80, 240), (100, 400)):
        C = sorted(rng.sample(range(1, span + 1), n))
        hosts.append((f"random {n} of [1,{span}]", C, span))
    hosts.append(("interval [1,50]", list(range(1, 51)), 50))
    Ls = (3, 4, 5, 6)
    T = a.targets
    if a.quick: hosts, Ls, T = hosts[:2], (3, 4), min(T, 4)
    jobs = []
    for name, C, span in hosts:
        targets = [[]] + [sorted(greedy_sidon(C, rng)) for _ in range(T)]
        for I in targets:   # the targets really are Sidon
            s = [x + y for x, y in itertools.combinations_with_replacement(I, 2)]
            assert len(s) == len(set(s))
        jobs.append((name, C, span, Ls, targets))
    with multiprocessing.Pool(min(len(jobs), max(1, a.jobs))) as pool:
        results = pool.map(host_job, jobs)
    tot_occ = Counter(); tot_notG = 0; tot_imp = 0; tot_lst = 0; tot_sp = 0; runs = 0
    for text, per_L in results:
        print(text, end='')
        for occ, agg, notG, imp, lst, nsp, nt in per_L:
            tot_occ.update(occ); tot_notG += notG; tot_imp += imp; tot_lst += lst; tot_sp += nsp; runs += nt
    print(f"TOTAL: {runs} runs; runs with an induced copy: " + ", ".join(f"{p} {tot_occ[p]}" for p in PATTERNS))
    print(f"TOTAL: imperfect terminal graphs (exact) {tot_imp}; with a listed obstruction (C5/C7/C9/C7bar) {tot_lst}; "
          f"terminal graphs outside 𝒢: {tot_notG}; with a K4 minor: {tot_sp}")
    # self-test of the K4-minor test on known graphs
    K4 = {0: {1, 2, 3}, 1: {0, 2, 3}, 2: {0, 1, 3}, 3: {0, 1, 2}}
    W5 = {5: {0, 1, 2, 3, 4}, **{i: {(i + 1) % 5, (i - 1) % 5, 5} for i in range(5)}}
    theta = {0: {1, 3, 5}, 1: {0, 2}, 2: {1, 6}, 3: {0, 4}, 4: {3, 6}, 5: {0, 6}, 6: {2, 4, 5}}
    assert not k4_minor_free(K4, K4) and not k4_minor_free(W5, W5) and k4_minor_free(theta, theta)
    print("ALL CHECKS PASSED")


if __name__ == '__main__':
    main()
    sys.exit(0)
