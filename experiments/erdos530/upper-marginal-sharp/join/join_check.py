#!/usr/bin/env python3
"""(C_max) under complete joins G1 v G2 (task t-9746dea30f).  Standard library only; every decision is exact.

Subcommands (see NOTES.md in this folder):
  facets JOIN       Theorem J (facet form): the listed side facets give STAB(G_i) exactly (vertex enumeration in
                    Fractions), each normalized sum (f1/f1_0, f2/f2_0) is valid and a facet of STAB(G1 v G2)
                    (n affinely independent tight stable sets), and, where C(#rows, n) <= --limit, the join list with
                    x >= 0 has exactly the stable sets of the join as vertices.  W5 is compared with ../antihole.
  rules JOIN        Exact marginals p of the generic maximum rule on the join (maximum cardinality, then maximum
                    a-weight) and of the generic maximum-a-weight rule (every-rule version, Lemma 1e of ../antihole),
                    for --samples random generic integer a per rational pi vector.  Checks Lemma R (the join rule is
                    the side comparison) against a definition-level brute force on --selftest samples, checks that the
                    gauge sum gamma1(y1) + gamma2(y2) equals the maximum over the explicit join facet list, and
                    reports the largest value of the join facets, which must be <= 1.
  slack             Example N (no value-only proof): exact numbers on K2 = K1 v K1 and P3 = K1 v (2K1), all in Fractions.
  p3                The two rules differ on a cone (NOTES.md Sec. 2): P3 = 2K1 v K1 with leaf weights 1, 2 and hub
                    weight 4.  At pi = 1/2 the maximum rule (cardinality first) has p = (3/8, 3/8, 3/8) and the
                    maximum-weight rule (dominant hub) p = (1/4, 1/4, 1/2); at hub retention 1 their expected weights
                    are 15/4 and 4.  Both by Lemma R and by brute force.  Also checks that the exact and the float
                    evaluators both reject a positive cross-side tie (W5, rim weights 1, 2, 4, 8, 16, hub weight 1).
JOIN is one of W5 (= C5 v K1), W7 (= C7 v K1), W9 (= C9 v K1; facets only, wheels.md), A7K1 or A7K2 (= complement of C7, v K1 or K2), C5K2 (= C5 v K2), C5K3 (= C5 v K3), C5C5 (= C5 v C5).
"""
import argparse, itertools, os, random, sys, time
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'antihole'))
import graphs as AG  # ../antihole/graphs.py: adjacency bitmasks of C<n>, A<n>, W<n> (standard library only)

JOINS = {'W5': ('C5', 'K1'), 'W7': ('C7', 'K1'), 'W9': ('C9', 'K1'),
         'A7K1': ('A7', 'K1'), 'A7K2': ('A7', 'K2'),
         'C5K2': ('C5', 'K2'), 'C5K3': ('C5', 'K3'), 'C5C5': ('C5', 'C5')}


# ---------------------------------------------------------------- graphs and polytopes
def side_graph(name):
    """(n, adj, stable sets, nontrivial facet list) of a side graph.  Facets: maximal cliques (rhs 1) and, for C<n>
    and A<n>, the rank inequality x(V) <= alpha (../antihole/graphs.py extra_ineqs)."""
    if name[0] == 'K':
        n = int(name[1:]); adj = [((1 << n) - 1) & ~(1 << i) for i in range(n)]
        extra = []
    elif name[0] == 'E':                       # E<n>: n isolated vertices (the edgeless graph, complement of K<n>)
        n = int(name[1:]); adj = [0] * n
        extra = []
    else:
        n, adj, _, _, _ = AG.graph(name); extra = AG.extra_ineqs(name)
    indep = [S for S in range(1 << n) if all(not (S >> u & 1 and adj[u] & S) for u in range(n))]
    cl = [S for S in range(1, 1 << n) if all((adj[u] | 1 << u) & S == S for u in range(n) if S >> u & 1)]
    maxcl = [Q for Q in cl if not any(R != Q and R & Q == Q for R in cl)]
    facets = [([1 if Q >> j & 1 else 0 for j in range(n)], 1) for Q in maxcl] + [(list(c), r) for c, r in extra]
    return n, adj, indep, facets


def join_graph(n1, adj1, n2, adj2):
    """Vertices 0..n1-1 are side 1, n1..n1+n2-1 side 2; every cross pair is an edge."""
    m1, m2 = (1 << n1) - 1, ((1 << n2) - 1) << n1
    adj = [adj1[i] | m2 for i in range(n1)] + [(adj2[j] << n1) | m1 for j in range(n2)]
    n = n1 + n2
    indep = [S for S in range(1 << n) if all(not (S >> u & 1 and adj[u] & S) for u in range(n))]
    return n, adj, indep


def solve(A, b):
    M = [[Fr(x) for x in r] + [Fr(bb)] for r, bb in zip(A, b)]
    m = len(M)
    for c in range(m):
        p = next((r for r in range(c, m) if M[r][c] != 0), None)
        if p is None: return None
        M[c], M[p] = M[p], M[c]
        for r in range(m):
            if r != c and M[r][c] != 0:
                f = M[r][c] / M[c][c]; M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[i][m] / M[i][i] for i in range(m)]


def rank(vecs):
    M = [[Fr(x) for x in v] for v in vecs]; r = 0
    if not M: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def vec(S, n): return [S >> i & 1 for i in range(n)]


def check_polytope(n, indep, facets, limit, label):
    """Validity, facet-ness and (if C(rows, n) <= limit) completeness of {x >= 0} + facets against STAB."""
    for c, r in facets:
        vals = [sum(c[u] for u in range(n) if S >> u & 1) for S in indep]
        assert max(vals) == r, (label, 'not valid or not tight', c, r)
        tight = [vec(S, n) + [1] for S, v in zip(indep, vals) if v == r]
        assert rank(tight) == n, (label, 'not a facet', c, r)
    rows = [([-1 if j == i else 0 for j in range(n)], 0) for i in range(n)] + facets
    total = 1
    for k in range(n): total = total * (len(rows) - k) // (k + 1)
    if total > limit:
        return f'{label}: n={n}, {len(facets)} nontrivial facets valid and facet-defining; completeness skipped ' \
               f'(C({len(rows)},{n}) = {total} > limit {limit}); it follows from Theorem J'
    verts = set()
    for comb in itertools.combinations(range(len(rows)), n):
        x = solve([rows[i][0] for i in comb], [rows[i][1] for i in comb])
        if x is None: continue
        if all(sum(c * xi for c, xi in zip(r, x)) <= rhs for r, rhs in rows): verts.add(tuple(x))
    assert all(all(xi in (0, 1) for xi in v) for v in verts), (label, 'fractional vertex')
    assert {sum(1 << i for i in range(n) if v[i] == 1) for v in verts} == set(indep), (label, 'vertex set != STAB')
    return f'{label}: n={n}, {len(facets)} nontrivial facets valid and facet-defining; ' \
           f'{total} systems -> {len(verts)} vertices = the {len(indep)} stable sets (complete)'


def join_facets(n1, f1, n2, f2):
    """Theorem J: the normalized sums (f1/r1, f2/r2), scaled to integers (r2 f1, r1 f2) <= r1 r2."""
    return [([r2 * x for x in c1] + [r1 * x for x in c2], r1 * r2) for c1, r1 in f1 for c2, r2 in f2]


def build(jn):
    return build_pair(*JOINS[jn])


def build_pair(s1, s2):
    n1, adj1, I1, F1 = side_graph(s1); n2, adj2, I2, F2 = side_graph(s2)
    n, adj, I = join_graph(n1, adj1, n2, adj2)
    return dict(s1=s1, s2=s2, n1=n1, adj1=adj1, I1=I1, F1=F1, n2=n2, adj2=adj2, I2=I2, F2=F2,
                n=n, adj=adj, I=I, F=join_facets(n1, F1, n2, F2))


# ---------------------------------------------------------------- facets subcommand
def cmd_facets(args):
    G = build(args.join)
    print(f'join {args.join} = {G["s1"]} v {G["s2"]}')
    print(' ', check_polytope(G['n1'], G['I1'], G['F1'], 10 ** 6, G['s1']))
    print(' ', check_polytope(G['n2'], G['I2'], G['F2'], 10 ** 6, G['s2']))
    # Lemma 0: the stable sets of the join are exactly the stable sets of one side.
    m1 = (1 << G['n1']) - 1
    side_sets = {S for S in G['I1']} | {S << G['n1'] for S in G['I2']}
    assert set(G['I']) == side_sets, 'Lemma 0'
    print(f'  Lemma 0: the {len(G["I"])} stable sets of the join are those of one side ({len(G["I1"])} + {len(G["I2"])} - 1)')
    print(' ', check_polytope(G['n'], G['I'], G['F'], args.limit, args.join + ' join list'))
    if args.join == 'W5':  # agreement with ../antihole (W6 there: rim 0..4, hub 5, same labels)
        n6, adj6, I6, _, _ = AG.graph('W6')
        assert adj6 == G['adj'], 'W5 adjacency differs from ../antihole W6'
        ah = [([1 if Q >> j & 1 else 0 for j in range(6)], 1) for Q in
              [S for S in range(1, 64) if bin(S).count('1') == 3 and all((adj6[u] | 1 << u) & S == S for u in range(6) if S >> u & 1)]]
        ah += AG.extra_ineqs('W6')
        norm = lambda c, r: tuple(Fr(x, r) for x in c)
        mine = {norm(c, r) for c, r in G['F']}
        assert mine <= {norm(c, r) for c, r in ah}, 'join facet not in the antihole W6 list'
        extra = {norm(c, r) for c, r in ah} - mine
        # the only antihole row not in the join list is the rim rank x(rim) <= 2, implied by the wheel row and x >= 0
        assert extra == {norm([1, 1, 1, 1, 1, 0], 2)}, extra
        print('  W5 agrees with ../antihole/graphs.py W6: same adjacency; join facets = antihole rows minus the '
              'redundant rim rank x(rim) <= 2 (implied by x(rim) + 2 x(hub) <= 2 and x(hub) >= 0)')
    return 0


# ---------------------------------------------------------------- exact marginals of the generic rules
def best_table(n, I, a, maxcard):
    """For every subset X of an n-vertex side: the key and the chosen set of the generic rule inside X.
    key = (|S|, a(S)) for the maximum rule, (a(S),) for the maximum-weight rule.  Ties are reported as None."""
    keyf = (lambda S: (bin(S).count('1'), sum(a[i] for i in range(n) if S >> i & 1))) if maxcard else \
           (lambda S: (sum(a[i] for i in range(n) if S >> i & 1),))
    keys = {S: keyf(S) for S in I}
    tab = []
    for X in range(1 << n):
        cand = [S for S in I if S & X == S]
        best = max(keys[S] for S in cand)
        win = [S for S in cand if keys[S] == best]
        if len(win) > 1: return None
        tab.append((best, win[0]))
    return tab


def probs(n, pis, D):
    """Integer numerators of P(X) over the common denominator D^n (pi_v = pis[v] / D)."""
    out = []
    for X in range(1 << n):
        p = 1
        for v in range(n): p *= pis[v] if X >> v & 1 else D - pis[v]
        out.append(p)
    return out


def cross_tie(t1, t2):
    """A positive key attained on both sides: the join rule would have two winners (not generic)."""
    return bool({k for k, _ in t1 if k[-1] != 0} & {k for k, _ in t2 if k[-1] != 0})


def join_marginals(G, a, pis, D, maxcard):
    """Exact p (numerators over D^n) of the generic rule on G1 v G2 via Lemma R, or None on a tie."""
    n1, n2 = G['n1'], G['n2']
    t1 = best_table(n1, G['I1'], a[:n1], maxcard); t2 = best_table(n2, G['I2'], a[n1:], maxcard)
    if t1 is None or t2 is None: return None
    if cross_tie(t1, t2): return None
    P1 = probs(n1, pis[:n1], D); P2 = probs(n2, pis[n1:], D)
    p = [0] * (n1 + n2)
    for X1 in range(1 << n1):
        k1, S1 = t1[X1]
        for X2 in range(1 << n2):
            k2, S2 = t2[X2]
            w = P1[X1] * P2[X2]
            if k1 > k2:
                for v in range(n1):
                    if S1 >> v & 1: p[v] += w
            elif k2 > k1:
                for v in range(n2):
                    if S2 >> v & 1: p[n1 + v] += w
            else:
                assert S1 == 0 and S2 == 0  # equal keys only when both sides are empty choices
    return p


def brute_rule(G, a, X, maxcard):
    """Definition-level rule on the join graph itself: best stable subset of X."""
    n = G['n']; cand = [S for S in G['I'] if S & X == S]
    key = (lambda S: (bin(S).count('1'), sum(a[i] for i in range(n) if S >> i & 1))) if maxcard else \
          (lambda S: (sum(a[i] for i in range(n) if S >> i & 1),))
    best = max(map(key, cand)); win = [S for S in cand if key(S) == best]
    assert len(win) == 1
    return win[0]


def brute_marginals(G, a, pis, D, maxcard):
    n = G['n']; P = probs(n, pis, D); p = [0] * n
    for X in range(1 << n):
        S = brute_rule(G, a, X, maxcard)
        for v in range(n):
            if S >> v & 1: p[v] += P[X]
    return p


def y_vector(p, pis, D, n):
    """y_v = p_v^2 / c_v = p_v^2 (2 - pi_v) / pi_v as Fractions (p over D^n)."""
    den = D ** n
    return [Fr(p[v], den) ** 2 * Fr(2 * D - pis[v], pis[v]) for v in range(n)]


def gauge(y, facets):
    return max(sum(c * yi for c, yi in zip(cc, y)) / r for cc, r in facets)


def rand_a(rng, n, kind):
    if kind == 0: return [rng.randint(1, 10 ** 6) for _ in range(n)]
    if kind == 1: return [int(10 ** rng.uniform(0, 6)) + rng.randint(0, 9) for _ in range(n)]
    v = [rng.randint(1, 10 ** 6) for _ in range(n)]        # one side scaled, to move the cross-side threshold
    s = rng.choice([1, 2, 3, 5, 10]); i0 = rng.randrange(n)
    return [x * s if i == i0 or rng.random() < 0.3 else x for i, x in enumerate(v)]


def pi_vectors(n, rng):
    """Rational retention vectors over the common denominator D = 100."""
    D = 100
    out = [('hom 1/10', [10] * n), ('hom 1/2', [50] * n), ('hom 9/10', [90] * n), ('hom 99/100 (near 1)', [99] * n)]
    for k in range(2): out.append((f'random #{k + 1}', [rng.randint(1, 99) for _ in range(n)]))
    out.append(('random near 1', [rng.randint(90, 99) for _ in range(n)]))
    return D, out


def cmd_rules(args):
    G = build(args.join); n, n1 = G['n'], G['n1']
    rng = random.Random(args.seed)
    D, pvs = pi_vectors(n, rng)
    print(f'join {args.join} = {G["s1"]} v {G["s2"]}: n = {n}, {len(G["F"])} join facets, '
          f'{args.samples} generic a per pi vector, {len(pvs)} pi vectors, seed {args.seed}')
    worst_all = {True: Fr(0), False: Fr(0)}; t0 = time.time(); selftests = 0
    for label, pis in pvs:
        print(f'  pi = {label}: ' + ' '.join(f'{x}/{D}' for x in pis))
        for maxcard in (True, False):
            worst, worst_a, ties, done = Fr(0), None, 0, 0
            while done < args.samples:
                a = rand_a(rng, n, done % 3)
                p = join_marginals(G, a, pis, D, maxcard)
                if p is None: ties += 1; continue
                if done < args.selftest:   # Lemma R against the definition on the join graph, per (pi, rule)
                    assert p == brute_marginals(G, a, pis, D, maxcard), ('Lemma R fails', a)
                    selftests += 1
                y = y_vector(p, pis, D, n)
                g = gauge(y[:n1], G['F1']) + gauge(y[n1:], G['F2'])
                if done < args.cross:        # Theorem J: gauge sum = max over the explicit join facet list
                    assert g == gauge(y, G['F']), 'gauge sum differs from the join facet maximum'
                assert g <= 1, ('VIOLATION', args.join, label, maxcard, a, pis, g)
                if g > worst: worst, worst_a = g, a
                done += 1
            worst_all[maxcard] = max(worst_all[maxcard], worst)
            print(f'    {"maximum rule (C_max)   " if maxcard else "max-weight (every rule)"}: '
                  f'max over join facets of sum w y / w0 = {float(worst):.9f}  (margin {float(1 - worst):.3e}; '
                  f'{ties} tied a redrawn) at a = {worst_a}')
    print(f'  Lemma R checked against brute force on {selftests} samples ({min(args.selftest, args.samples)} per (pi, rule)); Theorem J gauge identity on '
          f'{min(args.cross, args.samples)} samples per (pi, rule)')
    print(f'  RESULT {args.join}: no violation; largest value {float(worst_all[True]):.9f} (maximum rules), '
          f'{float(worst_all[False]):.9f} (every rule) ; {time.time() - t0:.1f}s')
    return 0


# ---------------------------------------------------------------- float hill-climb, exact recheck
def float_value(G, a, pis):
    """Float gauge sum for the generic maximum rule at real pis (search only; never a decision), or None on a tie
    inside a side or across sides, exactly as join_marginals."""
    n1, n2 = G['n1'], G['n2']
    t1 = best_table(n1, G['I1'], a[:n1], True); t2 = best_table(n2, G['I2'], a[n1:], True)
    if t1 is None or t2 is None or cross_tie(t1, t2): return None
    def pr(n, ps):
        out = []
        for X in range(1 << n):
            p = 1.0
            for v in range(n): p *= ps[v] if X >> v & 1 else 1 - ps[v]
            out.append(p)
        return out
    P1, P2 = pr(n1, pis[:n1]), pr(n2, pis[n1:])
    p = [0.0] * (n1 + n2)
    for X1 in range(1 << n1):
        k1, S1 = t1[X1]
        for X2 in range(1 << n2):
            k2, S2 = t2[X2]; w = P1[X1] * P2[X2]
            if k1 > k2:
                for v in range(n1):
                    if S1 >> v & 1: p[v] += w
            elif k2 > k1:
                for v in range(n2):
                    if S2 >> v & 1: p[n1 + v] += w
            else:
                assert S1 == 0 and S2 == 0
    y = [p[v] ** 2 * (2 - pis[v]) / pis[v] for v in range(n1 + n2)]
    g = lambda yy, F: max(sum(c * x for c, x in zip(cc, yy)) / r for cc, r in F)
    return g(y[:n1], G['F1']) + g(y[n1:], G['F2'])


def cmd_climb(args):
    """[numerical] hill-climb over (a, pi) for the maximum rule; the best point is rechecked exactly."""
    import math
    G = build(args.join); n = G['n']; rng = random.Random(args.seed); t0 = time.time()
    best_all = (-1.0, None, None)
    for start in range(args.starts):
        la = [rng.uniform(0, 6) for _ in range(n)]; lp = [rng.uniform(-3, 5) for _ in range(n)]
        cur = None
        for it in range(args.iters):
            if cur is not None:
                la2, lp2 = la[:], lp[:]
                for _ in range(rng.choice([1, 1, 2, 3])):
                    i = rng.randrange(n)
                    if rng.random() < 0.5: la2[i] += rng.gauss(0, 0.7)
                    else: lp2[i] = min(9.0, max(-9.0, lp2[i] + rng.gauss(0, 0.7)))
            else: la2, lp2 = la, lp
            a = [max(1, int(round(10 ** (x % 7) * 100))) for x in la2]
            pis = [1 / (1 + math.exp(-x)) for x in lp2]
            v = float_value(G, a, pis)
            if v is None: continue
            if cur is None or v >= cur: cur, la, lp = v, la2, lp2
        if cur is not None and cur > best_all[0]:
            best_all = (cur, [max(1, int(round(10 ** (x % 7) * 100))) for x in la], [1 / (1 + math.exp(-x)) for x in lp])
    v, a, pis = best_all
    D = 10 ** 6; num = [min(D - 1, max(1, round(x * D))) for x in pis]
    p = join_marginals(G, a, num, D, True)
    assert p is not None, 'tie at the best point'
    y = y_vector(p, num, D, n)
    g = gauge(y[:G['n1']], G['F1']) + gauge(y[G['n1']:], G['F2'])
    print(f'climb {args.join}: {args.starts} starts x {args.iters} steps, seed {args.seed}; best float value {v:.12f}')
    print(f'  best a = {a}')
    print(f'  best pi (rounded to 1/10^6) = {[x / D for x in num]}')
    print(f'  exact recheck at the rounded point: gauge sum = {float(g):.12f}, margin 1 - value = {float(1 - g):.3e} '
          f'({"VIOLATION" if g > 1 else "no violation"}) ; {time.time() - t0:.1f}s')
    assert g <= 1, ('VIOLATION', args.join, a, num, D, g)
    return 0


# ---------------------------------------------------------------- Example N
def cmd_slack(args):
    """K2 = K1 v K1 at equal weights: E alpha_a(K2_pi) > sqrt((E U)^2 + (E V)^2) for pi < 2 - sqrt 2, so a join
    proof cannot use only the side expectations E alpha; it must use Psi_i >= E alpha_i with its slack.
    P3 = K1 v 2K1 (hub weight 1/2, leaves weight 1, leaves at pi = 1/2, hub at pi = 1): the sufficient condition
    (A + B)^2 <= A^2 + c_h a_h^2 with A = E alpha_a(G_pi) fails, although P3 is perfect."""
    pi = Fr(1, 2)
    EU = pi; Emax = 1 - (1 - pi) ** 2
    lhs, rhs2 = Emax ** 2, 2 * EU ** 2
    print(f'K2, pi = 1/2, a = (1, 1): E max(U, V) = {Emax}, (E max)^2 = {lhs} > (EU)^2 + (EV)^2 = {rhs2}: {lhs > rhs2}')
    c = pi / (2 - pi); Psi2 = 2 * c   # Psi_i^2 = c (a = 1), sum of squares
    print(f'   but Psi_1^2 + Psi_2^2 = 2c = {Psi2} >= {lhs}: {Psi2 >= lhs}   (K2 is a clique; it holds)')
    A = 2 * pi; ah = Fr(1, 2); B = (1 - pi) ** 2 * ah   # hub present (pi_h = 1); hub wins only if no leaf present
    l, r = (A + B) ** 2, A ** 2 + ah ** 2
    print(f'P3: A = E alpha_a(2K1) = {A}, B = {B}: (A+B)^2 = {l} > A^2 + c_h a_h^2 = {r}: {l > r}')
    PsiP2 = 4 * c                     # Psi(2K1)^2 = (2 sqrt c)^2: STAB(2K1) is the unit box
    tgt = PsiP2 + 1 * ah ** 2         # c_h = 1 at pi_h = 1
    print(f'   true target (squared): Psi^2 + c_h a_h^2 = {PsiP2} + {ah ** 2} = {tgt} >= (A + B)^2 = {l}: {l <= tgt}'
          f'   (sqrt: {float(tgt) ** 0.5:.6f} >= {float(A + B)})')
    assert lhs > rhs2 and Psi2 >= lhs and l > r and l <= tgt and (l, tgt) == (Fr(81, 64), Fr(19, 12))
    return 0


# ---------------------------------------------------------------- P3: the two rules differ on a cone
def cmd_p3(args):
    """Rule distinction of NOTES.md Sec. 2 on P3 = 2K1 v K1 (leaves 0, 1 with weights 1, 2; hub 2 with weight 4)."""
    G = build_pair('E2', 'K1'); a = [1, 2, 4]; D = 2
    assert G['n'] == 3 and G['adj'] == [4, 4, 3], G['adj']          # the path 0 - 2 - 1
    want = {True: ([Fr(3, 8)] * 3, Fr(15, 4)), False: ([Fr(1, 4), Fr(1, 4), Fr(1, 2)], Fr(4))}
    for maxcard in (True, False):
        name = 'maximum rule (cardinality first, C_max)' if maxcard else 'maximum-weight rule (every rule)'
        p = join_marginals(G, a, [1, 1, 1], D, maxcard)
        assert p is not None and p == brute_marginals(G, a, [1, 1, 1], D, maxcard)
        pf = [Fr(x, D ** 3) for x in p]
        ph = join_marginals(G, a, [1, 1, 2], D, maxcard)         # hub retention 1
        assert ph is not None and ph == brute_marginals(G, a, [1, 1, 2], D, maxcard)
        ew = sum(Fr(x, D ** 3) * w for x, w in zip(ph, a))
        print(f'  {name}: pi = 1/2: p = ({", ".join(map(str, pf))}); pi_h = 1, leaves 1/2: E a(f(X)) = {ew}')
        assert (pf, ew) == want[maxcard], (maxcard, pf, ew)
    print('  so the dominant-hub calculation (phi_G = 1 - pi_h, phi_h = 1) is the every-rule (maximum-weight) case only')
    W = build('W5'); aw = [1, 2, 4, 8, 16, 1]
    assert join_marginals(W, aw, [1] * 6, 2, True) is None and float_value(W, aw, [0.5] * 6) is None
    print('  tie guard: W5 with rim weights (1, 2, 4, 8, 16), hub weight 1, pi = 1/2 has the cross-side tie '
          '{rim 0} vs {hub}; join_marginals and float_value both return None')
    return 0


def main():
    if not __debug__: raise SystemExit('run with assertions enabled (no -O)')
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    f = sub.add_parser('facets'); f.add_argument('join', choices=sorted(JOINS)); f.add_argument('--limit', type=int, default=30000)
    r = sub.add_parser('rules'); r.add_argument('join', choices=sorted(JOINS))
    r.add_argument('--samples', type=int, default=1000); r.add_argument('--seed', type=int, default=1)
    r.add_argument('--selftest', type=int, default=20); r.add_argument('--cross', type=int, default=50)
    sub.add_parser('slack'); sub.add_parser('p3')
    c = sub.add_parser('climb'); c.add_argument('join', choices=sorted(JOINS))
    c.add_argument('--starts', type=int, default=20); c.add_argument('--iters', type=int, default=400)
    c.add_argument('--seed', type=int, default=1)
    args = ap.parse_args()
    if args.cmd == 'climb' and (args.starts < 1 or args.iters < 1): ap.error('--starts and --iters must be >= 1')
    if args.cmd == 'rules' and (args.samples < 1 or args.selftest < 0 or args.cross < 0):
        ap.error('--samples must be >= 1, --selftest and --cross >= 0')
    if args.cmd == 'facets' and args.limit < 1: ap.error('--limit must be >= 1')
    rc = {'facets': cmd_facets, 'rules': cmd_rules, 'slack': cmd_slack, 'p3': cmd_p3, 'climb': cmd_climb}[args.cmd](args)
    print(f'[{args.cmd}] rc={rc} : python3 -B join_check.py ' + ' '.join(sys.argv[1:]))
    return rc


if __name__ == '__main__':
    sys.exit(main())
