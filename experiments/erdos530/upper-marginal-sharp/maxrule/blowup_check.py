#!/usr/bin/env python3
"""Exact check (Fractions) of the blow-up identity of NOTES §7:
  sum_v w_v p_v^2 on the clique blow-up G  ==  q/(2-q) * sum_i w_i rho_i g_i^2,
  rho_i = 1-(1-q)^(2 n_i),  g_i = P(i in F(O) | i in O),
for rules 'F on the occupied pattern O, first present vertex per chosen clique', by full enumeration of X."""
import itertools, random
from fractions import Fraction as Fr

def check(H_n, H_E, sizes, q, F, w):
    verts = [(i, j) for i in range(H_n) for j in range(sizes[i])]
    N = len(verts); p = [Fr(0)] * N
    for X in range(1 << N):
        pr = Fr(1)
        for k in range(N): pr *= q if X >> k & 1 else 1 - q
        O = 0
        for k, (i, j) in enumerate(verts):
            if X >> k & 1: O |= 1 << i
        S = F[O]
        for i in range(H_n):
            if S >> i & 1:
                k = min(k for k, (ii, j) in enumerate(verts) if ii == i and X >> k & 1)
                p[k] += pr
    # the induced rule on G is valid: chosen points pairwise non-adjacent because S is independent in H
    lhs = sum(w[i] * p[k] ** 2 for k, (i, j) in enumerate(verts))
    rhs = Fr(0)
    for i in range(H_n):
        pi_i = 1 - (1 - q) ** sizes[i]
        # g_i = P(i in F(O) | i in O), O_{-i} independent with probs pi_k
        g = Fr(0)
        for O in range(1 << H_n):
            if not (O >> i & 1): continue
            pr = Fr(1)
            for k in range(H_n):
                if k == i: continue
                pk = 1 - (1 - q) ** sizes[k]
                pr *= pk if O >> k & 1 else 1 - pk
            if F[O] >> i & 1: g += pr
        rho = 1 - (1 - q) ** (2 * sizes[i])
        rhs += w[i] * rho * g ** 2
    rhs *= q / (2 - q)
    return lhs, rhs

def mis_rule(H_n, adj, rng):
    F = {}
    for O in range(1 << H_n):
        best, cands = -1, []
        for I in range(1 << H_n):
            if I & ~O: continue
            if any((I >> v & 1) and (adj[v] & I) for v in range(H_n)): continue
            c = bin(I).count('1')
            if c > best: best, cands = c, [I]
            elif c == best: cands.append(I)
        F[O] = rng.choice(cands)
    return F

rng = random.Random(1)
cases = [('C5', 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], [2, 2, 2, 1, 1]),
         ('C4', 4, [(0, 1), (1, 2), (2, 3), (3, 0)], [2, 3, 1, 2]),
         ('P3', 3, [(0, 1), (1, 2)], [3, 3, 3])]
for name, n, E, sizes in cases:
    adj = [0] * n
    for u, v in E: adj[u] |= 1 << v; adj[v] |= 1 << u
    for q in (Fr(1, 3), Fr(1, 2)):
        for t in range(2):
            F = mis_rule(n, adj, rng)
            w = [Fr(rng.randint(1, 5)) for _ in range(n)]
            lhs, rhs = check(n, E, sizes, q, F, w)
            assert lhs == rhs, (name, q, lhs, rhs)
            print(f'{name} sizes={sizes} q={q} w={[int(x) for x in w]}: both sides = {lhs} (exact)')
print('blow-up identity: all cases exact')
