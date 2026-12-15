r"""Erdős #530 (C_max) attack B, terminal/NOTES.md §2: exact checks for Proposition U (universality of the
proved terminal properties) and Lemma A (additivity of (C_max) over components).

Part U.  For a prime p, P = {2pk + (k^2 mod p) + 1 : 0 <= k < p} is a Sidon set in [1, M], M = 2p^2 (Erdős–Turán).
Tile P by floor(p/|H|) disjoint copies of a graph H (consecutive elements of P) and check exactly:
  - P is Sidon (all sums a+b, a <= b, distinct), so U has no additive quadruple and no 3-AP v + w = 2a;
  - every positive difference of U occurs once, so every seed S has excess V_S = 0, and the incidences
    S x (U \ S) have distinct distances that avoid the positive differences of S (D = 0);
  - max degree = Δ(H), and α(G) = copies·α(H);
  - Δ(H) < L at the ambient M_amb = 6^16 >= M (L = ceil(M_amb^(1/16)) = 6). At M = 2p^2 itself L = 2, which no
    H here meets, so P ⊆ [1, M] ⊆ [1, M_amb] is checked inside the larger ambient interval. The zero counts above
    do not depend on the ambient; only (T1) does;
  - (T2'): the ordered progressions v + w = 2a on U are exactly the |U| diagonal ones v = w = a.
Part A.  E α_a^max is additive over components: exact Fractions on G = H1 ⊔ H2 for random a and π.
Part T.  Translates of one pattern: Θ(m) copies of a non-complete H at x_j + h (h a Sidon pattern, spacing B)
have exactly C(k,2)·#nonedges(H) edge-free additive quadruples, far above the terminal bound Q_4 = o(M).
Part R.  On a Sidon U every positive distance has one pair, so R(d) = s_u s_v <= q^2/c < 1 for c = q/(2-q) and for
c = d(q) = q(2+q^3)/3 at q in (0,1): A_0 is empty and Lemma 2 never applies Lemma 1 with nonzero endpoint weights.
Part O.  Corollary U per rule family (cx-brisk-tern's review 40367): on the 4-cycle 0-1-2-3-0 at q = 1/2 with
         a = (4,3,1,3), the best maximum rule has E a(f(X)) = 4, and the best of all 24 lexicographic orders 63/16.
Part D.  The limits of §4 (cx-brisk-tern's review 40060): (i) the edgeless G on {1,3} doubled by t = 1 at q = 1/4
has c = 1/7, R(1), R(2), R(3) = 21/16, 7/8, 7/16, and Γ at the one heavy distance is the path 1-2-3-4, not a matching
(2t = 2 is a difference of G); with t, 2t outside D(G) the pairs at distance t are exactly the matching v <-> v+t;
(ii) {1,3,8} and its +20 translate have exactly 3 additive quadruples and are an edgeless terminal output of the
refinement (refine_sim.refine) for every L = 3..8 and the targets [], {1,3,8}, {1,8,21}, {3,21,28}.
Run: python3 universal_check.py   (standard library only; exits 1 on any failure)."""
import itertools, random, sys
from fractions import Fraction as Fr
if not __debug__: raise RuntimeError("run with assertions enabled")

def cycle(n): return n, {(i, (i + 1) % n) for i in range(n)}
def antihole(n):
    return n, {(i, j) for i in range(n) for j in range(i + 1, n) if (j - i) % n not in (1, n - 1)}
def wheel(r):  # rim C_r on 0..r-1, hub r
    return r + 1, {(i, (i + 1) % r) for i in range(r)} | {(i, r) for i in range(r)}
def petersen():
    return 10, {(i, (i + 1) % 5) for i in range(5)} | {(i, i + 5) for i in range(5)} | \
               {(5 + i, 5 + (i + 2) % 5) for i in range(5)}
def claw(): return 4, {(0, 1), (0, 2), (0, 3)}
GRAPHS = {'C5': cycle(5), 'W5 (5-wheel)': wheel(5), 'C7bar': antihole(7), 'Petersen': petersen(),
          'claw K13': claw(), 'C9': cycle(9)}

def adjm(n, E):
    adj = [0] * n
    for i, j in E:
        assert i != j
        adj[i] |= 1 << j; adj[j] |= 1 << i
    return adj
def alpha_w(n, adj, w, X):
    """(max cardinality, max a-weight among max-cardinality, max weight overall) over independent subsets of X"""
    best = (0, 0)
    xs = [v for v in range(n) if X >> v & 1]
    for r in range(len(xs) + 1):
        for S in itertools.combinations(xs, r):
            m = sum(1 << v for v in S)
            if any(adj[v] & m for v in S): continue
            best = max(best, (r, sum(w[v] for v in S)))
    return best

def part_u(p):
    assert p > 2 and all(p % d for d in range(2, int(p ** 0.5) + 1)), "p must be prime"
    P = [2 * p * k + (k * k % p) + 1 for k in range(p)]
    M = 2 * p * p
    assert min(P) >= 1 and max(P) <= M and len(set(P)) == p
    sums = [a + b for a, b in itertools.combinations_with_replacement(P, 2)]
    assert len(sums) == len(set(sums)), "P is not Sidon"
    diffs = [abs(a - b) for a, b in itertools.combinations(P, 2)]
    assert len(diffs) == len(set(diffs)), "a positive difference repeats"
    Pset = set(P)
    assert not any((v + w) % 2 == 0 and (v + w) // 2 in Pset for v, w in itertools.combinations(P, 2)), "3-AP"
    M_amb = 6 ** 16
    L_amb = next(l for l in itertools.count(1) if l ** 16 >= M_amb)   # ceil(M_amb^(1/16)), exact
    L_own = next(l for l in itertools.count(1) if l ** 16 >= M)
    assert M <= M_amb and L_amb == 6 and L_own == 2
    print(f"p = {p}: P Sidon in [1, {M}], |P| = {p}, m = sqrt(M) = {M ** 0.5:.2f}; "
          f"{len(sums)} sums and {len(diffs)} positive differences all distinct, no 3-AP")
    print(f"  (T1) is checked at the ambient M_amb = 6^16 = {M_amb} (L = ceil(M_amb^(1/16)) = {L_amb}); "
          f"at M = {M} itself L = {L_own}")
    for name, (n, E) in GRAPHS.items():
        adj = adjm(n, E)
        a_H = alpha_w(n, adj, [0] * n, (1 << n) - 1)[0]
        k = p // n
        U = P[:k * n]
        # G = k copies of H on consecutive blocks of U
        edges = {(U[c * n + i], U[c * n + j]) for c in range(k) for i, j in E}
        deg = {u: 0 for u in U}
        for a, b in edges: deg[a] += 1; deg[b] += 1
        dmax = max(deg.values())
        assert dmax == max(bin(x).count('1') for x in adj)
        # every edge lies inside one block, so the blocks are the components and α(G) = k·α(H)
        block = {u: i // n for i, u in enumerate(U)}
        assert all(block[a] == block[b] for a, b in edges)
        aG = k * a_H
        assert dmax < L_amb, "(T1) fails at the ambient M"
        prog = sum(1 for v in U for w in U if (v + w) % 2 == 0 and (v + w) // 2 in set(U))
        assert prog == len(U), "(T2'): a non-diagonal progression"
        print(f"  H = {name:13s} |H| = {n:2d}, Δ(H) = {dmax}, α(H) = {a_H}: {k} copies, |U| = {len(U)}, "
              f"|E| = {len(edges)}, α(G) = {aG} = {aG / M ** 0.5:.4f}·m, Δ(H) < L = {L_amb}, quadruples 0, "
              f"ordered progressions {prog} = |U| (diagonal only), V = D = 0")

def part_a(trials=12, seed=5):
    rng = random.Random(seed)
    pairs = [(cycle(5), cycle(4)), (cycle(5), (3, {(0, 1), (1, 2)})), (wheel(5), (2, {(0, 1)}))]
    for t in range(trials):
        (n1, E1), (n2, E2) = pairs[t % len(pairs)]
        n = n1 + n2
        adj = adjm(n, set(E1) | {(i + n1, j + n1) for i, j in E2})
        adj1, adj2 = adjm(n1, E1), adjm(n2, E2)
        a = [rng.randint(0, 9) for _ in range(n)]
        pi = [Fr(rng.randint(1, 9), 10) for _ in range(n)]
        def expect(nn, ad, w, pis):
            tot = Fr(0)
            for X in range(1 << nn):
                pr = Fr(1)
                for v in range(nn): pr *= pis[v] if X >> v & 1 else 1 - pis[v]
                tot += pr * alpha_w(nn, ad, w, X)[1]
            return tot
        whole = expect(n, adj, a, pi)
        parts = expect(n1, adj1, a[:n1], pi[:n1]) + expect(n2, adj2, a[n1:], pi[n1:])
        assert whole == parts, (t, whole, parts)
    print(f"Part A: E α_a^max(G1 ⊔ G2) = E α_a^max(G1) + E α_a^max(G2) exactly in {trials} random (a, π) cases")

def additive_quadruples(U):
    by_sum = {}
    for a, b in itertools.combinations(sorted(U), 2):
        by_sum.setdefault(a + b, []).append((a, b))
    for prs in by_sum.values():
        for (a, b), (c, d) in itertools.combinations(prs, 2):
            yield (a, b, c, d)          # disjoint since a < b, c < d, a + b = c + d, (a,b) != (c,d)

def part_t(pp=23):
    n, E = cycle(5)
    h = [0, 1, 3, 7, 12]                 # Sidon pattern
    B = 64                               # spacing > 4·max(h)
    X = [B * (2 * pp * k + (k * k % pp)) for k in range(pp)]
    U = [x + hi for x in X for hi in h]
    edges = {frozenset((x + h[i], x + h[j])) for x in X for i, j in E}
    nonedges = n * (n - 1) // 2 - len(E)
    count = sum(1 for Q in additive_quadruples(U)
                if not any(frozenset(e) in edges for e in itertools.combinations(Q, 2)))
    expect = pp * (pp - 1) // 2 * nonedges
    assert count == expect, (count, expect)
    M = max(U)
    print(f"Part T: {pp} translates of C5 at B·(Sidon) + {{0,1,3,7,12}} in [1, {M}]: "
          f"{count} = C({pp},2)·{nonedges} edge-free additive quadruples (|U| = {len(U)}, sqrt(M) = {M ** 0.5:.1f})")

def part_d():
    q = Fr(1, 4); c = q / (2 - q)
    assert c == Fr(1, 7)
    V = [1, 3, 2, 4]                                 # G = {1,3}, G + 1 = {2,4}, edgeless, p_v = q
    R = {d: sum(q * q / c for u in V for v in V if v - u == d) for d in (1, 2, 3)}
    assert R == {1: Fr(21, 16), 2: Fr(7, 8), 3: Fr(7, 16)}
    gamma = sorted((u, v) for u in V for v in V if v - u in [d for d in R if R[d] > 1])
    assert gamma == [(1, 2), (2, 3), (3, 4)]          # the path 1-2-3-4
    rng = random.Random(7); checked = 0
    for _ in range(300):                             # matching criterion: t, 2t not in D(G)
        G = sorted(rng.sample(range(1, 40), rng.randint(2, 6))); t = rng.randint(1, 60)
        DG = {b - a for a in G for b in G if b > a}
        W = set(G) | {g + t for g in G}
        if len(W) < 2 * len(G): continue
        pairs = sorted((u, v) for u in W for v in W if v - u == t)
        if t not in DG and 2 * t not in DG:
            assert pairs == sorted((g, g + t) for g in G); checked += 1
    import os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from refine_sim import refine
    C = [1, 3, 8, 21, 23, 28]
    assert len(list(additive_quadruples(C))) == 3
    for L in range(3, 9):
        for I in ([], [1, 3, 8], [1, 8, 21], [3, 21, 28]):
            U, adj, F, E, *_ = refine(C, I, L)
            assert sorted(U) == C and not F and not E
    print(f"Part D: doubling {{1,3}} by t = 1 at q = 1/4: c = 1/7, R = 21/16, 7/8, 7/16, Γ = path 1-2-3-4; "
          f"matching criterion t, 2t ∉ D(G) checked on {checked} random cases; "
          f"{{1,3,8}} ∪ ({{1,3,8}} + 20): 3 additive quadruples, edgeless terminal output for L = 3..8")

def part_o():
    E = {frozenset(e) for e in ((0, 1), (1, 2), (2, 3), (3, 0))}
    a = (4, 3, 1, 3)
    def maxsets(X):
        for r in range(len(X), -1, -1):
            L = [S for S in itertools.combinations(sorted(X), r)
                 if all(frozenset(p) not in E for p in itertools.combinations(S, 2))]
            if L:
                return L
    subs = [[i for i in range(4) if m >> i & 1] for m in range(16)]   # q = 1/2: each X has probability 1/16
    best_rule = sum(Fr(max(sum(a[v] for v in S) for S in maxsets(X)), 16) for X in subs)
    def lex(order):
        return sum(Fr(sum(a[v] for v in min(maxsets(X), key=lambda S: sorted(order.index(v) for v in S))), 16)
                   for X in subs)
    best_lex = max(lex(list(o)) for o in itertools.permutations(range(4)))
    assert best_rule == 4 and best_lex == Fr(63, 16)
    print(f"Part O: C4 at q = 1/2, a = (4,3,1,3): best maximum rule E a(f(X)) = {best_rule}, "
          f"best of the 24 lexicographic orders = {best_lex}")

def part_r():
    for k in range(1, 100):
        q = Fr(k, 100)
        for c in (q / (2 - q), q * (2 + q ** 3) / 3):
            assert q * q / c < 1
    print("Part R: q^2/c < 1 at q = k/100, k = 1..99, for c = q/(2-q) and c = q(2+q^3)/3 (exact)")

if __name__ == '__main__':
    part_t()
    part_r()
    part_d()
    part_u(101)
    part_a()
    part_o()
    print("ALL CHECKS PASSED")
    sys.exit(0)
