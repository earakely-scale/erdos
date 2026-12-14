"""Named small graphs for the antihole scripts: adjacency bitmasks, independence number and a symmetry group.
  C<n>: the cycle C_n.   A<n>: the antihole, the complement of C_n (n >= 5).
  W<n>: the odd wheel on n vertices: rim C_{n-1} on 0..n-2 (n-1 odd), hub n-1 adjacent to the whole rim.
C and A have the dihedral group of order 2n as automorphisms (complementation keeps automorphisms);
W has the dihedral group of its rim (hub fixed)."""
def graph(name):
    kind, n = name[0], int(name[1:])
    assert kind in 'CAW' and n >= 3 and (kind == 'C' or n >= 5) and (kind != 'W' or n % 2 == 0), name
    m = n - 1 if kind == 'W' else n          # length of the (rim) cycle
    cyc = lambda i, j: (i - j) % m in (1, m - 1)
    adj = [0] * n
    for i in range(n):
        for j in range(n):
            if i == j: continue
            if kind == 'W': e = i == n - 1 or j == n - 1 or cyc(i, j)
            else: e = cyc(i, j) if kind == 'C' else not cyc(i, j)
            if e: adj[i] |= 1 << j
    for i in range(n):            # symmetric, loopless
        assert not adj[i] >> i & 1 and all((adj[j] >> i & 1) == (adj[i] >> j & 1) for j in range(n))
    indep = [m for m in range(1 << n) if all(not (m >> u & 1 and adj[u] & m) for u in range(n))]
    alpha = max(bin(m).count('1') for m in indep)
    syms = []
    for r in range(m):
        syms.append([(v + r) % m for v in range(m)] + [n - 1] * (n - m))
        syms.append([(r - v) % m for v in range(m)] + [n - 1] * (n - m))
    for p in syms:                # each is an automorphism
        assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
    return n, adj, indep, alpha, syms

def extra_ineqs(name):
    """Valid inequalities (coefficient list, rhs) of STAB(G) besides x >= 0 and the clique inequalities:
    the rank inequality x(V) <= alpha for C and A; for the wheel W<n> (rim k-perfect: k = (n-2)/2)
    the rim rank inequality x(rim) <= k and the odd-wheel inequality x(rim) + k x(hub) <= k."""
    n, adj, I, alpha, _ = graph(name)
    if name[0] in 'CA': return [([1] * n, alpha)]
    k = (n - 2) // 2
    return [([1] * (n - 1) + [0], k), ([1] * (n - 1) + [k], k)]
