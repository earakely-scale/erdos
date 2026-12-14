"""Exact check that STAB(G) = {x >= 0, x(Q) <= 1 for every maximal clique Q, and the inequalities extra_ineqs(G)}
for a named graph G (graphs.py): the rank inequality x(V) <= alpha(G) for C<n> and A<n>; the rim rank and odd-wheel
inequalities for W<n>. Every vertex of the right-hand polytope (all choices of n tight constraints, solved in Fractions,
kept if feasible) must be a 0/1 vector, hence a stable set of G.  Usage: python3 stab_check.py A7"""
import sys, itertools, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from graphs import graph, extra_ineqs
if not __debug__: raise RuntimeError("run with assertions enabled")
name = sys.argv[1]; n, adj, I, alpha, _ = graph(name)
cl = [m for m in range(1, 1 << n) if all((adj[u] | 1 << u) & m == m for u in range(n) if m >> u & 1)]
maxcl = [Q for Q in cl if not any(R != Q and R & Q == Q for R in cl)]
rows = [([-1 if j == i else 0 for j in range(n)], 0) for i in range(n)]
rows += [([1 if Q >> j & 1 else 0 for j in range(n)], 1) for Q in maxcl]
rows += [(c, r) for c, r in extra_ineqs(name)]
for c, r in extra_ineqs(name):   # each extra inequality is valid and tight on some stable set
    assert max(sum(c[u] for u in range(n) if S >> u & 1) for S in I) == r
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
verts = set(); systems = 0
for comb in itertools.combinations(range(len(rows)), n):
    systems += 1
    x = solve([rows[i][0] for i in comb], [rows[i][1] for i in comb])
    if x is None: continue
    if all(sum(c * xi for c, xi in zip(r, x)) <= rhs for r, rhs in rows): verts.add(tuple(x))
frac = [v for v in verts if any(xi not in (0, 1) for xi in v)]
assert not frac, f"fractional vertex {frac[0]}"
for v in verts:
    S = sum(1 << i for i in range(n) if v[i] == 1)
    assert S in I, "vertex is not a stable set"
assert len(verts) == len(I), "every stable set is a vertex of the 0/1 polytope"
print(f'{name}: alpha {alpha}, {len(maxcl)} maximal cliques of sizes {sorted({bin(Q).count("1") for Q in maxcl})}; '
      f'{systems} systems, {len(verts)} vertices, all 0/1 stable sets: STAB({name}) = nonnegativity + clique + {extra_ineqs(name)}')
