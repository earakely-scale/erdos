#!/usr/bin/env python3
"""Exact s* of the random-side repair (../NOTES.md §6, route 1 of §9) for EVERY generic maximum-a rule
("maximum cardinality, then largest a-weight", a generic) on small graphs, at pi == q (task t-7cf08db10c).

Repair. Outcome (X, X') of two independent retentions. K = {v : v in f(X_{-v}+v) and v in f(X'_{-v}+v)},
R = X | X'. J_conf = K&R minus one side (fair coin) of every connected component of G[K&R] with >= 2
vertices; an isolated vertex of G[K&R] always survives. J = f(X) with probability lam, J_conf otherwise.
s* = max_{lam in [0,1]} min_v P(v in J) / (rho gamma_v^2), rho = q(2-q), gamma_v = P(v in f(X_{-v}+v)).

Exact. Every probability is a polynomial in q with integer counts (by |Y| for gamma, by |X|+|X'| for
P(v in J_conf), counted in half-units), evaluated in Fractions. Each v gives an affine line
L_v(lam) = A_v + lam*B_v, so phi(lam) = min_v L_v is concave piecewise linear and its maximum on [0,1] is
attained at 0, 1 or a crossing of two lines in (0,1): all are evaluated (no grid).

Rules. A DFS over the branching subsets X (G[X] has >= 2 maximum independent sets), in order of size,
chooses f(X) and keeps the rows a(f(X)) > a(T); feasibility is decided exactly by near1.Cone (cycle
certificate, exact witness pool, exact Fraction simplex). Every leaf is a rule with an integer witness a,
and every leaf is re-derived from its witness by near1.rule_full and asserted equal. Rules are reduced
up to graph automorphisms (s* is invariant at pi == q).

Stage climb: the exact minimum over all labelled max-a rules at each pi printed by the all-rule
hill-climbs (logs/conf_climb_*.log), for comparison with their records.
Stages (all by default): graphs | crosscheck | bipartite | table | climb. Exit code 0 iff every assertion holds.
Usage: python3 conf_small.py [--q 1/2 1/5 1/10] [--stages ...] [--crosscheck-rules 60]"""
import argparse, itertools, os, sys, time
from fractions import Fraction as Fr

if not __debug__:
    sys.exit("conf_small.py checks with assert: run it without -O")

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(1, os.path.join(os.path.dirname(HERE), 'search'))
from near1 import Graph, Cone, rule_full, popcount, is_bipartite  # noqa: E402
from graphs import to_graph6  # noqa: E402  (search/graphs.py)


# ---------------------------------------------------------------- graphs

def adj_of(n, E):
    adj = [0] * n
    for u, v in E:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def connected(adj):
    n = len(adj)
    seen, stack = 1, [0]
    while stack:
        u = stack.pop()
        new = adj[u] & ~seen
        seen |= new
        stack += [x for x in range(n) if new >> x & 1]
    return seen == (1 << n) - 1


def permute(adj, p):
    """Graph with vertex u renamed p[u]."""
    n = len(adj)
    out = [0] * n
    for u in range(n):
        for x in range(n):
            if adj[u] >> x & 1:
                out[p[u]] |= 1 << p[x]
    return out


def canon_key(adj):
    n = len(adj)
    return min(tuple(permute(adj, p)) for p in itertools.permutations(range(n)))


def connected_graphs(n):
    pairs = [(u, v) for v in range(n) for u in range(v)]
    seen = {}
    for m in range(1 << len(pairs)):
        adj = adj_of(n, [pairs[i] for i in range(len(pairs)) if m >> i & 1])
        if not connected(adj):
            continue
        key = canon_key(adj)
        if key not in seen:
            seen[key] = adj
    return sorted(seen.values(), key=lambda a: (sum(map(popcount, a)), to_graph6(a)))


def automorphisms(adj):
    n = len(adj)
    return [p for p in itertools.permutations(range(n)) if permute(adj, p) == list(adj)]


NAMED = {  # recognisable names; matched up to isomorphism
    'K1': (1, []), 'K2': (2, [(0, 1)]), 'P3=K12': (3, [(0, 1), (1, 2)]), 'K3': (3, [(0, 1), (1, 2), (0, 2)]),
    'P4': (4, [(0, 1), (1, 2), (2, 3)]), 'K13': (4, [(0, 1), (0, 2), (0, 3)]),
    'C4=K22': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]), 'paw': (4, [(0, 1), (1, 2), (0, 2), (2, 3)]),
    'diamond': (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]), 'K4': (4, list(itertools.combinations(range(4), 2))),
    'P5': (5, [(0, 1), (1, 2), (2, 3), (3, 4)]), 'K14': (5, [(0, 1), (0, 2), (0, 3), (0, 4)]),
    'C5': (5, [(i, (i + 1) % 5) for i in range(5)]), 'K23': (5, [(a, b) for a in (0, 1) for b in (2, 3, 4)]),
    'W5': (5, [(i, (i + 1) % 4) for i in range(4)] + [(i, 4) for i in range(4)]),
    'K5': (5, list(itertools.combinations(range(5), 2))),
    'C4+pend': (5, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4)]),
}
# the four n = 6 graphs of the task, with climb_obstr_graphs.OBS's labelling
N6 = {
    'C6': (6, [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5)]),
    'C6chord': (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3)]),
    'prism': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]),
    'K33': (6, [(a, b) for a in (0, 1, 2) for b in (3, 4, 5)]),
}


def graph_name(adj):
    key = canon_key(adj)
    for nm, (n, E) in NAMED.items():
        if n == len(adj) and canon_key(adj_of(n, E)) == key:
            return nm
    return ''


# ---------------------------------------------------------------- rules

def enumerate_rules(adj):
    """All generic maximum-a rules: list of (f, witness a), f a tuple indexed by X."""
    G = Graph(adj)
    n = G.n
    order = sorted(range(1 << n), key=lambda X: (popcount(X), X))
    branch = [X for X in order if len(G.fam(X)[1]) > 1]
    base = [G.fam(X)[1][0] for X in range(1 << n)]
    leaves = []

    def dfs(i, cone, choice):
        if i == len(branch):
            f = list(base)
            for X, S in zip(branch, choice):
                f[X] = S
            leaves.append((tuple(f), tuple(cone.a)))
            return
        X = branch[i]
        M = G.fam(X)[1]
        for S in M:
            c = cone.try_add(S, [T for T in M if T != S])
            if c is not None:
                choice.append(S)
                dfs(i + 1, c, choice)
                choice.pop()

    sys.setrecursionlimit(10000)
    dfs(0, Cone(n), [])
    fs = set()
    for f, a in leaves:
        full = rule_full(adj, a)  # raises if a is not generic
        assert all(full[X] == f[X] for X in range(1 << n)), "witness does not realise its rule"
        for X in range(1 << n):
            al, M = G.fam(X)
            assert f[X] in M
        fs.add(f)
    assert len(fs) == len(leaves), "duplicate rules"
    return leaves, len(branch)


def act(f, p, n):
    """The rule f transported by the automorphism p: X -> p(f(p^{-1} X))."""
    inv = [0] * n
    for u in range(n):
        inv[p[u]] = u
    pm = lambda S, q: sum(1 << q[u] for u in range(n) if S >> u & 1)
    return tuple(pm(f[pm(X, inv)], p) for X in range(1 << n))


def rule_classes(adj, leaves):
    n = len(adj)
    auts = automorphisms(adj)
    reps = {}
    for f, a in leaves:
        key = min(act(f, p, n) for p in auts)
        if key not in reps:
            reps[key] = [f, a, 0]
        reps[key][2] += 1
    assert sum(r[2] for r in reps.values()) == len(leaves)
    return [tuple(r) for r in reps.values()], len(auts)


# ---------------------------------------------------------------- exact probabilities

def iso_table(adj):
    """iso[U] = vertices of U isolated in G[U]."""
    n = len(adj)
    return [sum(1 << v for v in range(n) if U >> v & 1 and not adj[v] & U) for U in range(1 << n)]


def count_polys(adj, f, iso):
    """Integer counts. cg[v][k] = #{Y in V-v, |Y| = k : v in f(Y+v)}.
    cc[v][k] = sum over pairs (X, X') with |X|+|X'| = k of 2*[v in K&R, isolated] + 1*[v in K&R, not isolated]
    (half-units of P(v in J_conf) given the pair)."""
    n = len(adj)
    N = 1 << n
    inK = [sum(1 << v for v in range(n) if f[X | 1 << v] >> v & 1) for X in range(N)]
    cg = [[0] * n for _ in range(n)]
    for v in range(n):
        for Y in range(N):
            if not Y >> v & 1 and inK[Y] >> v & 1:
                cg[v][popcount(Y)] += 1
    pc = [popcount(X) for X in range(N)]
    hist = {}
    for X in range(N):
        kX = inK[X]
        for X2 in range(N):
            KR = kX & inK[X2] & (X | X2)
            if KR:
                key = (KR, pc[X] + pc[X2])
                hist[key] = hist.get(key, 0) + 1
    cc = [[0] * (2 * n + 1) for _ in range(n)]
    for (U, k), c in hist.items():
        for v in range(n):
            if U >> v & 1:
                cc[v][k] += c * (2 if iso[U] >> v & 1 else 1)
    return cg, cc


def probs(n, cg, cc, q):
    """Exact gamma_v and P(v in J_conf) at pi == q."""
    qp = [q ** k for k in range(2 * n + 1)]
    rp = [(1 - q) ** k for k in range(2 * n + 1)]
    g = [sum(cg[v][k] * qp[k] * rp[n - 1 - k] for k in range(n)) for v in range(n)]
    pc = [sum(cc[v][k] * qp[k] * rp[2 * n - k] for k in range(2 * n + 1)) / 2 for v in range(n)]
    return g, pc


def sstar(n, g, pc, q):
    """Exact max over lam in [0,1] of min_v L_v(lam); returns (s*, lam*, argmin vertices at lam*)."""
    return sstar_pi(n, g, pc, [q] * n)


def sstar_pi(n, g, pc, pi):
    """The same for heterogeneous retention pi (exact if the inputs are Fractions)."""
    lines = []
    for v in range(n):
        tgt = pi[v] * (2 - pi[v]) * g[v] ** 2
        assert tgt > 0  # gamma_v >= prod_{u != v} (1 - pi_u) > 0: f({v}) = {v}
        lines.append((pc[v] / tgt, (pi[v] * g[v] - pc[v]) / tgt))
    cands = {Fr(0), Fr(1)}
    for (A1, B1), (A2, B2) in itertools.combinations(lines, 2):
        if B1 != B2:
            lam = (A2 - A1) / (B1 - B2)
            if 0 < lam < 1:
                cands.add(lam)
    best = None
    for lam in sorted(cands):
        val = min(A + lam * B for A, B in lines)
        if best is None or val > best[0]:
            best = (val, lam)
    val, lam = best
    arg = [v for v, (A, B) in enumerate(lines) if A + lam * B == val]
    return val, lam, arg


def probs_pi(adj, f, iso, pi, one=1):
    """gamma_v and P(v in J_conf) for heterogeneous pi, straight from the pair sum (Fractions if pi is)."""
    n = len(adj)
    N = 1 << n
    w = []
    for X in range(N):
        p = one
        for v in range(n):
            p = p * (pi[v] if X >> v & 1 else 1 - pi[v])
        w.append(p)
    inK = [sum(1 << v for v in range(n) if f[X | 1 << v] >> v & 1) for X in range(N)]
    g = [sum(w[Y] for Y in range(N) if not Y >> v & 1 and inK[Y] >> v & 1) / (1 - pi[v]) for v in range(n)]
    hist = {}
    for X in range(N):
        kX, wX = inK[X], w[X]
        for X2 in range(N):
            KR = kX & inK[X2] & (X | X2)
            if KR:
                hist[KR] = hist.get(KR, 0) + wX * w[X2]
    pc = [sum(h * (2 if iso[U] >> v & 1 else 1) for U, h in hist.items() if U >> v & 1) / 2 for v in range(n)]
    return g, pc


def rule_sstar(adj, f, iso, qs):
    n = len(adj)
    cg, cc = count_polys(adj, f, iso)
    out = {}
    for q in qs:
        g, pc = probs(n, cg, cc, q)
        out[q] = sstar(n, g, pc, q) + (g, pc)
    return out


# ---------------------------------------------------------------- stages

def fmt(x, d=6):
    return f'{float(x):.{d}f}'


def stage_graphs(say):
    want = {1: 1, 2: 1, 3: 2, 4: 6, 5: 21}
    out = []
    for n in range(1, 6):
        gs = connected_graphs(n)
        assert len(gs) == want[n], (n, len(gs))
        out += [(graph_name(a) or to_graph6(a), a) for a in gs]
    say(f'[graphs] connected graphs up to isomorphism: n=1..5 -> {[want[n] for n in range(1, 6)]} '
        f'(total {len(out)}; OEIS A001349), plus {list(N6)}')
    for nm, (n, E) in N6.items():
        a = adj_of(n, E)
        assert connected(a)
        out.append((nm, a))
    names = [nm for nm, _ in out]
    assert len(set(names)) == len(names)
    return out


def stage_crosscheck(graphs, want, say):
    """Float cross-check against the accepted conf_repair.pconf and maxrule_lp.gammas, and against
    conf_repair.best_s's 201-point grid (which can never exceed the exact maximum)."""
    import numpy as np  # noqa: F401  (conf_repair needs numpy/scipy)
    from conf_repair import pconf, best_s
    from maxrule_lp import gammas
    done, worst_g, worst_p, worst_s = 0, 0.0, 0.0, 0.0
    qs = [Fr(1, 2), Fr(1, 5), Fr(3, 10)]
    for nm, adj in graphs:
        n = len(adj)
        if n < 3:
            continue
        leaves, _ = enumerate_rules(adj)
        iso = iso_table(adj)
        step = max(1, len(leaves) // 4)
        for f, a in leaves[::step][:4]:
            q = qs[done % 3]
            s, lam, _, g, pc = rule_sstar(adj, f, iso, [q])[q]
            # the count polynomials agree exactly with the direct Fraction pair sum of probs_pi
            assert probs_pi(adj, f, iso, [q] * n, Fr(1)) == (g, pc)
            pi = [float(q)] * n
            gf = gammas(n, list(f), pi)
            Pf = pconf(n, adj, list(f), pi)
            worst_g = max(worst_g, max(abs(float(g[v]) - gf[v]) for v in range(n)))
            worst_p = max(worst_p, max(abs(float(pc[v]) - Pf[v]) for v in range(n)))
            gs, _ = best_s(n, list(f), pi, Pf)
            assert gs <= float(s) + 1e-12, (nm, a, gs, s)
            worst_s = max(worst_s, float(s) - gs)
            done += 1
    assert worst_g < 1e-12 and worst_p < 1e-12
    assert done >= want, done
    say(f'[crosscheck] {done} rules on {sum(1 for nm, a in graphs if len(a) >= 3)} graphs (n >= 3), q in 1/2, 1/5, 3/10: '
        f'max |gamma - maxrule_lp.gammas| = {worst_g:.1e}, max |P(J_conf) - conf_repair.pconf| = {worst_p:.1e}; '
        f'grid best_s <= exact s* always, max gap {worst_s:.2e}; count polynomials == direct Fraction pair sum on all {done}')


def stage_bipartite(say):
    """conf_bipartite.md's exact values, from the max-a rule with the tie side's witness weights."""
    checks = [
        # (graph, edges, witness a, q, expected s*, label)
        ('K12', 3, [(0, 1), (0, 2)], (3, 1, 1), Fr(3, 4), Fr(61888, 62575), 'K_{1,2}, ties to the centre'),
        ('K22', 4, [(0, 1), (1, 2), (2, 3), (3, 0)], (3, 1, 3, 1), Fr(3, 4), Fr(79744, 80905), 'K_{2,2}, ties to the a-side'),
        ('K12', 3, [(0, 1), (0, 2)], (3, 1, 1), Fr(1, 2), Fr(25, 27), 'K_{1,2}, ties to the centre (§2 table)'),
        ('K16', 7, [(0, i) for i in range(1, 7)], (9, 1, 1, 1, 1, 1, 1), Fr(1, 5), Fr(13, 15), 'K_{1,6}, ties to the centre (§2 table)'),
    ]
    for nm, n, E, a, q, want, label in checks:
        adj = adj_of(n, E)
        f = rule_full(adj, a)
        s, lam, arg, g, pc = rule_sstar(adj, tuple(f[X] for X in range(1 << n)), iso_table(adj), [q])[q]
        assert s == want, (nm, s, want)
        say(f'[bipartite] {label}, q = {q}: exact s* = {s} = {fmt(s)} (lam* = {lam}) == conf_bipartite.md')


def stage_table(graphs, qs, say, details):
    summary = []
    for nm, adj in graphs:
        n = len(adj)
        t0 = time.time()
        leaves, nb = enumerate_rules(adj)
        reps, naut = rule_classes(adj, leaves)
        iso = iso_table(adj)
        res = [(f, a, mult, rule_sstar(adj, f, iso, qs)) for f, a, mult in reps]
        g6 = to_graph6(adj)
        bip = is_bipartite(adj)
        say(f'{nm} ({g6}, n={n}, {"bipartite" if bip else "non-bipartite"}, m={sum(map(popcount, adj)) // 2}): {nb} branching subsets, {len(leaves)} rules, '
            f'{len(reps)} classes under {naut} automorphisms ({time.time() - t0:.1f} s)')
        for q in qs:
            lo = min(res, key=lambda r: r[3][q][0])
            hi = max(res, key=lambda r: r[3][q][0])
            slo, lamlo, arglo = lo[3][q][:3]
            shi, lamhi = hi[3][q][:2]
            nlo = sum(1 for r in res if r[3][q][0] == slo)
            say(f'  q={q}: min s* = {fmt(slo)} = {slo} (lam* = {lamlo}, tight at {arglo}; {nlo} class(es)) '
                f'witness a = {lo[1]}; max s* = {fmt(shi)} = {shi} (lam* = {lamhi}) witness a = {hi[1]}')
            summary.append((nm, n, q, len(leaves), len(reps), slo, lo[1], lamlo, shi, hi[1], bip))
            if details:
                for f, a, mult, r in res:
                    say(f'    a={a} x{mult}: s*={fmt(r[q][0])} lam*={r[q][1]}')
    return summary


def stage_climb(say, maxn):
    """Min of s* over all LABELLED max-a rules at the pi printed by the all-rule hill-climbs
    (logs/conf_climb_*.log, rounded to 3 decimals there), for the climbed graphs with n <= maxn.
    [numerical] Every rule is screened in floats (the exclusion of the others is not certified);
    the minimiser (and every rule within 1e-9 of it) is recomputed exactly in Fractions."""
    import re
    from climb_obstr_graphs import OBS
    pat = re.compile(r'^(\S+): adversarial min s\* = ([0-9.]+) at pi=\[([^\]]*)\]')
    rows = []
    for tag in 'abcK':
        for line in open(os.path.join(HERE, 'logs', f'conf_climb_{tag}.log')):
            m = pat.match(line)
            if m:
                rows.append((m.group(1), float(m.group(2)), [Fr(x.strip()) for x in m.group(3).split(',')], tag))
    assert len(rows) == 19, len(rows)  # 7 + 5 + 3 + 4 graphs
    for name, climb, pi, tag in rows:
        if name not in OBS and name[0] == 'K' and name[1:].isdigit():
            k = int(name[1:])
            n, E = k, list(itertools.combinations(range(k), 2))
        else:
            n, E = OBS[name]
        if n > maxn:
            say(f'[climb] {name} (n={n}): skipped (n > {maxn}); hill-climb {climb:.5f}')
            continue
        adj = adj_of(n, E)
        assert len(pi) == n
        leaves, _ = enumerate_rules(adj)
        iso = iso_table(adj)
        pif = [float(x) for x in pi]
        vals = []
        for f, a in leaves:
            g, pc = probs_pi(adj, f, iso, pif, 1.0)
            vals.append((sstar_pi(n, g, pc, pif)[0], f, a))
        lo = min(v for v, _, _ in vals)
        exact = []
        for v, f, a in vals:
            if v <= lo + 1e-9:
                g, pc = probs_pi(adj, f, iso, pi, Fr(1))
                s, lam, arg = sstar_pi(n, g, pc, pi)
                assert abs(float(s) - v) < 1e-9
                exact.append((s, lam, a))
        s, lam, a = min(exact)
        say(f'[climb] {name} (n={n}, {"bipartite" if is_bipartite(adj) else "non-bipartite"}, {tag}) at pi={[str(x) for x in pi]}: '
            f'all-rule climb {climb:.5f}; min over {len(leaves)} max-a rules = {fmt(s)} = {s} (float screen; lam* = {fmt(lam, 4)}), '
            f'witness a = {a}; gap {float(s) - climb:+.5f}')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--q', nargs='+', default=['1/2', '1/5', '1/10'])
    ap.add_argument('--stages', nargs='+', default=['graphs', 'crosscheck', 'bipartite', 'table', 'climb'],
                    choices=['graphs', 'crosscheck', 'bipartite', 'table', 'climb'])
    ap.add_argument('--climb-maxn', type=int, default=6)
    ap.add_argument('--crosscheck-rules', type=int, default=60)
    ap.add_argument('--only', nargs='*', default=None, help='restrict the table to these graph names')
    ap.add_argument('--details', action='store_true', help='print s* of every rule class')
    args = ap.parse_args()
    qs = [Fr(x) for x in args.q]
    assert all(0 < q < 1 for q in qs)
    say = lambda s: print(s, flush=True)
    t0 = time.time()
    graphs = stage_graphs(say)
    if args.only:
        graphs = [(nm, a) for nm, a in graphs if nm in args.only]
        assert graphs, 'no graph matches --only'
    if 'crosscheck' in args.stages:
        stage_crosscheck(graphs, args.crosscheck_rules if not args.only else 1, say)
    if 'bipartite' in args.stages:
        stage_bipartite(say)
    if 'table' in args.stages:
        summary = stage_table(graphs, qs, say, args.details)
        for q in qs:
            row = min((r for r in summary if r[2] == q), key=lambda r: r[5])
            say(f'[summary] q={q}: min over all {len(graphs)} graphs and all max-a rules: s* = {fmt(row[5])} = {row[5]} '
                f'on {row[0]} (witness a = {row[6]}, lam* = {row[7]}); '
                f'{"ABOVE" if row[5] > Fr(3, 4) else "NOT above"} 3/4')
            nb = [r for r in summary if r[2] == q and not r[10]]
            if not nb:  # e.g. --only on bipartite graphs (the domino is bipartite)
                continue
            row = min(nb, key=lambda r: r[5])
            say(f'[summary] q={q}: min over the {len(nb)} non-bipartite graphs: s* = {fmt(row[5])} = {row[5]} on {row[0]} '
                f'(witness a = {row[6]}, lam* = {row[7]})')
    if 'climb' in args.stages:
        stage_climb(say, args.climb_maxn)
    say(f'ALL STAGES PASSED ({time.time() - t0:.0f} s)')


if __name__ == '__main__':
    main()
