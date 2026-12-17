"""Named small graphs for the antihole scripts: adjacency bitmasks, independence number and a symmetry group.
  C<n>: the cycle C_n.   A<n>: the antihole, the complement of C_n (n >= 5).
  W<n>: the odd wheel on n vertices: rim C_{n-1} on 0..n-2 (n-1 odd), hub n-1 adjacent to the whole rim.
The exact7 runner also accepts g6:<graph6>:<weights separated by commas>:<rhs>,
with the automorphisms preserving those weights.
C and A have the dihedral group of order 2n as automorphisms (complementation keeps automorphisms);
W has the dihedral group of its rim (hub fixed)."""
def _graph6_facet(name):
    """g6:<graph6>:<comma-separated positive integer weights>:<positive integer rhs>."""
    import sys
    from pathlib import Path
    base = str(Path(__file__).resolve().parent.parent)
    if base not in sys.path:
        sys.path.insert(0, base)
    from search.graphs import automorphisms, from_graph6, to_graph6

    _, code, coeffs, bound = name.split(':')
    assert code and 1 <= ord(code[0]) - 63 <= 8   # n = 8 admitted for linegraph/ENUM7.md (t-9215289d12)
    adj = from_graph6(code)
    n = len(adj)
    assert to_graph6(adj) == code, "invalid or noncanonical graph6 padding"
    w = tuple(map(int, coeffs.split(',')))
    rhs = int(bound)
    assert len(w) == n and min(w) > 0 and rhs > 0
    indep = [s for s in range(1 << n) if all(not (s >> i & 1 and adj[i] & s) for i in range(n))]
    syms = [p for p in automorphisms(adj) if all(w[i] == w[p[i]] for i in range(n))]
    return (n, adj, indep, max(s.bit_count() for s in indep), syms), (w, rhs)


def graph(name):
    if name.startswith('g6:'):
        return _graph6_facet(name)[0]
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
    if name.startswith('g6:'):
        return [_graph6_facet(name)[1]]
    n, adj, I, alpha, _ = graph(name)
    if name[0] in 'CA': return [([1] * n, alpha)]
    k = (n - 2) // 2
    return [([1] * (n - 1) + [0], k), ([1] * (n - 1) + [k], k)]
