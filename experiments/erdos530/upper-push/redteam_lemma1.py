#!/usr/bin/env python3
"""Red-team attack A1 on Lemma 1 of NOTES.md (upper-push):

    sum_v w_v p_v^2 <= d(q) alpha_w(G),   d(q) = q(2 + q^3)/3,

for every graph G, nonnegative weights w and every rule selecting an
independent set I of the Bernoulli-q induced subgraph G_q (p_v = Pr[v in I]).

The adversary picks G, w and the rule.  Reductions (all exact):
* sum_v w_v p_v^2 is convex in the rule's law, so deterministic rules suffice,
  and enlarging I only raises every p_v, so each retained set R may choose a
  maximal independent subset of G[R].
* For a fixed rule, max_w sum_v w_v c_v / alpha_w is the LP
  max{c.w : w >= 0, w(I) <= 1 for every maximal independent I}; its optimum is
  a vertex of that polytope, so we enumerate the polytope's vertices exactly.
* For a fixed vertex w, the rule is optimised exactly (exhaustively) when the
  rule space is small, and otherwise by ascent on the linearisation
  (each R picks the set maximising sum_{v in S} w_v p_v; convexity makes each
  sweep non-decreasing) from many starts, including every priority order.

Everything that is reported is recomputed in exact rational arithmetic.
Run: python3 -B redteam_lemma1.py [max_n=5] [seed=1]
"""
import itertools
import random
import sys
from fractions import Fraction as F

QS = [F(1, 64), F(1, 10), F(1, 3), F(1, 2), F(4, 5), F(19, 20)]


def d(q):
    return q * (2 + q ** 3) / 3


def clique_value(q):
    """sup over cliques of the priority rule: sum_i (q(1-q)^(i-1))^2."""
    return q / (2 - q)


def graphs_up_to_iso(n):
    """One representative edge set per isomorphism class of graphs on n vertices."""
    pairs = list(itertools.combinations(range(n), 2))
    perms = list(itertools.permutations(range(n)))
    seen = set()
    reps = []
    for mask in range(1 << len(pairs)):
        edges = frozenset(pairs[i] for i in range(len(pairs)) if mask >> i & 1)
        canon = min(
            tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in edges)) for p in perms
        )
        if canon in seen:
            continue
        seen.add(canon)
        reps.append(canon)
    return reps


def adjacency(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def independent(mask, adj):
    m = mask
    while m:
        v = (m & -m).bit_length() - 1
        if adj[v] & mask:
            return False
        m &= m - 1
    return True


def maximal_independent_subsets(R, adj, n):
    subs = []
    sub = R
    while True:
        if independent(sub, adj):
            # maximal inside R?
            ok = True
            for v in range(n):
                if R >> v & 1 and not sub >> v & 1 and not adj[v] & sub:
                    ok = False
                    break
            if ok:
                subs.append(sub)
        if sub == 0:
            break
        sub = (sub - 1) & R
    return subs


def solve_exact(A, b):
    """Solve the square system A x = b over Q; None if singular."""
    n = len(A)
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [x - f * y for x, y in zip(M[r], M[c])]
    return [M[r][n] for r in range(n)]


def polytope_vertices(n, maxsets):
    """Vertices of {w >= 0 : w(I) <= 1 for I in maxsets}, exactly."""
    cons = []  # (row, rhs)
    for I in maxsets:
        cons.append(([F(1) if I >> v & 1 else F(0) for v in range(n)], F(1)))
    for v in range(n):
        cons.append(([F(-1) if u == v else F(0) for u in range(n)], F(0)))
    verts = set()
    for combo in itertools.combinations(range(len(cons)), n):
        A = [cons[i][0] for i in combo]
        b = [cons[i][1] for i in combo]
        x = solve_exact(A, b)
        if x is None:
            continue
        if all(sum(r[j] * x[j] for j in range(n)) <= rhs for r, rhs in cons):
            verts.add(tuple(x))
    return [list(v) for v in verts if any(v)]


def marginals(n, rule, q):
    """rule: dict R -> chosen independent mask.  Exact if q is a Fraction."""
    p = [0] * n
    for R, S in rule.items():
        k = bin(R).count("1")
        pr = q ** k * (1 - q) ** (n - k)
        m = S
        while m:
            v = (m & -m).bit_length() - 1
            p[v] += pr
            m &= m - 1
    return p


def objective(w, p):
    return sum(wv * pv * pv for wv, pv in zip(w, p))


def alpha_w(w, maxsets, n):
    return max(sum(w[v] for v in range(n) if I >> v & 1) for I in maxsets)


def ascend(n, w, choices, qf, start):
    """Linearisation ascent for fixed w (floats).  Returns (value, rule)."""
    rule = dict(start)
    best = objective(w, marginals(n, rule, qf))
    while True:
        p = marginals(n, rule, qf)
        new = {}
        for R, opts in choices.items():
            new[R] = max(opts, key=lambda S: sum(w[v] * p[v] for v in range(n) if S >> v & 1))
        val = objective(w, marginals(n, new, qf))
        if val <= best + 1e-15:
            return best, rule
        best, rule = val, new


def priority_rule(order, choices, n):
    rule = {}
    for R, opts in choices.items():
        # greedy in the given order inside R
        S = 0
        for v in order:
            if R >> v & 1 and not adjacency_cache[0][v] & S:
                S |= 1 << v
        rule[R] = S
    return rule


adjacency_cache = [None]


def attack_graph(n, edges, rng, restarts):
    adj = adjacency(n, edges)
    adjacency_cache[0] = adj
    full = (1 << n) - 1
    maxsets = maximal_independent_subsets(full, adj, n)
    choices = {R: maximal_independent_subsets(R, adj, n) for R in range(1, 1 << n)}
    space = 1
    for opts in choices.values():
        space *= len(opts)
    verts = polytope_vertices(n, maxsets)
    results = {}
    for q in QS:
        qf = float(q)
        best = (-1.0, None, None)
        for w in verts:
            wf = [float(x) for x in w]
            if space <= 5000:
                keys = list(choices)
                for combo in itertools.product(*(choices[R] for R in keys)):
                    rule = dict(zip(keys, combo))
                    val = objective(wf, marginals(n, rule, qf))
                    if val > best[0]:
                        best = (val, w, rule)
                continue
            starts = [priority_rule(o, choices, n) for o in itertools.permutations(range(n))]
            starts += [
                {R: rng.choice(opts) for R, opts in choices.items()} for _ in range(restarts)
            ]
            for st in starts:
                val, rule = ascend(n, wf, choices, qf, st)
                if val > best[0]:
                    best = (val, w, rule)
        _, w, rule = best
        p = marginals(n, rule, q)  # exact
        lhs = objective(w, p)
        aw = alpha_w(w, maxsets, n)
        ratio = lhs / (d(q) * aw)
        results[q] = (ratio, w, rule, space <= 5000)
    return results


def main():
    max_n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = random.Random(seed)
    worst = {q: (F(-1), None) for q in QS}
    count = 0
    exhaustive = 0
    for n in range(1, max_n + 1):
        for edges in graphs_up_to_iso(n):
            res = attack_graph(n, edges, rng, restarts=40)
            count += 1
            for q, (ratio, w, rule, exh) in res.items():
                exhaustive += exh
                assert ratio <= 1, ("Lemma 1 violated", n, edges, q, w, ratio)
                if ratio > worst[q][0]:
                    worst[q] = (ratio, (n, edges, w))
    print(f"graphs attacked: {count} (all isomorphism classes on 1..{max_n} vertices)")
    print(f"(graph, q) cases optimised exhaustively over all rules: {exhaustive}")
    print("q        max ratio sum w p^2/(d(q) alpha_w)   clique q/(2-q)/d(q)   attained by")
    for q in QS:
        ratio, (n, edges, w) = worst[q]
        cl = clique_value(q) / d(q)
        print(
            f"{str(q):7s}  {float(ratio):.12f}                 {float(cl):.12f}        "
            f"n={n} edges={list(edges)} w={[str(x) for x in w]}"
        )
        assert ratio <= 1
    print("violations: 0")


if __name__ == "__main__":
    main()
