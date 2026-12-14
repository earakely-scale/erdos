"""Exact checks for Lemma 1 at the clique constant q/(2-q) for fixed-priority greedy rules.

Run:  python3 -B check_greedy.py   (about a minute; output in check_greedy.log)

1. Every graph on n <= 5 vertices (one per isomorphism class: 1, 2, 4, 11, 34), every
   priority order, and every pair (S, S') of retained sets.  The script checks that
   A u B is independent, where A = I(S) n J(S') and B = I(S') n J(S).
2. It checks the per-vertex certificate exactly in Fractions, at six retentions q:
       ((2-q)/q) p_v^2  <=  P(v in A u B).
   Because A u B is a random independent set, this proves sum w p^2 <= q/(2-q) alpha_w
   for every w >= 0 at once.  It also checks the identity P(v in A) = p_v^2/q.
3. As a direct check, random integer weights are compared with alpha_w computed exactly.
4. Cliques: sum p^2 = q(1-(1-q)^{2n})/(2-q) exactly, which tends to q/(2-q).
   Also d(q) - q/(2-q) = q(1-q)^3(1+q)/(3(2-q)).
5. The path y-a-b-z with the maximum-independent-set rule (ties broken in the order
   a, b, y, z): S = {y,a} and S' = {b,z} give A = {a} and B = {b}, which are adjacent.
   So the pointwise step fails for that rule.
"""

import random
from fractions import Fraction as F
from itertools import combinations, permutations

QS = (F(1, 64), F(1, 10), F(1, 3), F(1, 2), F(4, 5), F(19, 20))


def popcount(x):
    return bin(x).count("1")


def graphs_up_to_iso(n):
    """One labelled representative (the minimal edge bitmask) per isomorphism class."""
    pairs = list(combinations(range(n), 2))
    index = {p: i for i, p in enumerate(pairs)}
    perms = list(permutations(range(n)))
    seen = set()
    reps = []
    for mask in range(1 << len(pairs)):
        edges = [p for i, p in enumerate(pairs) if mask >> i & 1]
        canon = min(
            sum(1 << index[tuple(sorted((s[a], s[b])))] for a, b in edges) for s in perms
        )
        if canon not in seen:
            seen.add(canon)
            reps.append([p for i, p in enumerate(pairs) if canon >> i & 1])
    return reps


def adjacency(n, edges):
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def independent_table(n, adj):
    return [all(not (adj[v] & m) for v in range(n) if m >> v & 1) for m in range(1 << n)]


def greedy(S, order, adj):
    chosen = 0
    for v in order:
        if S >> v & 1 and not adj[v] & chosen:
            chosen |= 1 << v
    return chosen


def marginals(n, rule_of):
    """p_v as integer polynomial coefficients: coeff[v][k] = #{S : |S| = k, v in I(S)}."""
    coeff = [[0] * (n + 1) for _ in range(n)]
    for S in range(1 << n):
        k = popcount(S)
        chosen = rule_of[S]
        for v in range(n):
            if chosen >> v & 1:
                coeff[v][k] += 1
    return coeff


def evaluate(coeff, q, total):
    return sum(c * q**k * (1 - q) ** (total - k) for k, c in enumerate(coeff))


def alpha_w(n, indep, w):
    return max(sum(w[v] for v in range(n) if m >> v & 1) for m in range(1 << n) if indep[m])


def check_greedy_all_graphs(rng):
    counts = {}
    worst = F(0)
    cases = 0
    for n in range(1, 6):
        reps = graphs_up_to_iso(n)
        counts[n] = len(reps)
        for edges in reps:
            adj = adjacency(n, edges)
            indep = independent_table(n, adj)
            for order in permutations(range(n)):
                rule = [greedy(S, order, adj) for S in range(1 << n)]
                J = [
                    sum(1 << v for v in range(n) if rule[S | 1 << v] >> v & 1)
                    for S in range(1 << n)
                ]
                union = [[0] * (2 * n + 1) for _ in range(n)]
                inA = [[0] * (2 * n + 1) for _ in range(n)]
                for S in range(1 << n):
                    for T in range(1 << n):
                        A = rule[S] & J[T]
                        B = rule[T] & J[S]
                        assert indep[A | B], (n, edges, order, S, T)
                        assert A & B & ~(rule[S] & rule[T]) == 0
                        k = popcount(S) + popcount(T)
                        for v in range(n):
                            if (A | B) >> v & 1:
                                union[v][k] += 1
                            if A >> v & 1:
                                inA[v][k] += 1
                pc = marginals(n, rule)
                for q in QS:
                    p = [evaluate(pc[v], q, n) for v in range(n)]
                    for v in range(n):
                        pu = evaluate(union[v], q, 2 * n)
                        assert (2 - q) / q * p[v] ** 2 <= pu, (n, edges, order, q, v)
                        assert evaluate(inA[v], q, 2 * n) == p[v] ** 2 / q
                    for _ in range(2):
                        w = [rng.randint(0, 9) for _ in range(n)]
                        a = alpha_w(n, indep, w)
                        lhs = sum(w[v] * p[v] ** 2 for v in range(n))
                        assert lhs * (2 - q) <= q * a, (n, edges, order, q, w)
                        if a:
                            worst = max(worst, lhs * (2 - q) / (q * a))
                    cases += 1
    assert counts == {1: 1, 2: 2, 3: 4, 4: 11, 5: 34}, counts
    print(f"graphs per n (up to isomorphism): {counts}")
    print(f"greedy: {cases} (graph, order, q) cases, every pair (S,S') has A u B independent;")
    print("  per-vertex certificate ((2-q)/q) p_v^2 <= P(v in A u B) holds exactly; P(v in A) = p_v^2/q")
    print(f"  random integer weights: largest sum w p^2 / (q/(2-q) alpha_w) = {worst} (= {float(worst):.6f}) <= 1")


def check_cliques():
    for q in QS:
        for n in range(1, 9):
            adj = adjacency(n, list(combinations(range(n), 2)))
            order = tuple(range(n))
            rule = [greedy(S, order, adj) for S in range(1 << n)]
            pc = marginals(n, rule)
            p = [evaluate(pc[v], q, n) for v in range(n)]
            assert p == [q * (1 - q) ** i for i in range(n)]
            total = sum(x * x for x in p)
            assert total == q * (1 - (1 - q) ** (2 * n)) / (2 - q)
            assert q / (2 - q) - total == q * (1 - q) ** (2 * n) / (2 - q)
        d = q * (2 + q**3) / 3
        assert d - q / (2 - q) == q * (1 - q) ** 3 * (1 + q) / (3 * (2 - q))
    print("cliques K_1..K_8, identity order: p_i = q(1-q)^(i-1) and")
    print("  sum p^2 = q(1-(1-q)^(2n))/(2-q), so the gap to q/(2-q) is q(1-q)^(2n)/(2-q) -> 0;")
    print("  d(q) - q/(2-q) = q(1-q)^3(1+q)/(3(2-q)) at every tested q")


def check_path_example(rng):
    y, a, b, z = 0, 1, 2, 3
    n = 4
    adj = adjacency(n, [(y, a), (a, b), (b, z)])
    indep = independent_table(n, adj)
    ties = (a, b, y, z)

    def max_rule(S):
        best = None
        for m in range(1 << n):
            if m & ~S or not indep[m]:
                continue
            key = (popcount(m), tuple(m >> v & 1 for v in ties))
            if best is None or key > best[0]:
                best = (key, m)
        return best[1]

    rule = [max_rule(S) for S in range(1 << n)]
    J = [sum(1 << v for v in range(n) if rule[S | 1 << v] >> v & 1) for S in range(1 << n)]
    S = 1 << y | 1 << a
    T = 1 << b | 1 << z
    A = rule[S] & J[T]
    B = rule[T] & J[S]
    assert rule[S] == 1 << a and rule[S | 1 << b] == 1 << y | 1 << b
    assert rule[T] == 1 << b and rule[T | 1 << a] == 1 << a | 1 << z
    assert A == 1 << a and B == 1 << b and not indep[A | B]
    # The path is perfect, so the expectation bound still holds for this rule.
    pc = marginals(n, rule)
    for q in QS:
        p = [evaluate(pc[v], q, n) for v in range(n)]
        for _ in range(20):
            w = [rng.randint(0, 9) for _ in range(n)]
            assert sum(w[v] * p[v] ** 2 for v in range(n)) * (2 - q) <= q * alpha_w(n, indep, w)
    print("path y-a-b-z, maximum-independent-set rule (ties a,b,y,z): S={y,a}, S'={b,z} give")
    print("  I(S)={a}, I(S+b)={y,b}, I(S')={b}, I(S'+a)={a,z}, so A={a} and B={b} are adjacent;")
    print("  the expectation bound still holds for this rule (the path is perfect), checked at 20 random w per q")


def main():
    rng = random.Random(530)
    check_cliques()
    check_path_example(rng)
    check_greedy_all_graphs(rng)
    print("all checks passed")


if __name__ == "__main__":
    main()
