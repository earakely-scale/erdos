"""Pure-Python generation of all graphs on n vertices up to isomorphism, plus the filters the
(C_max) search uses. Graphs are tuples adj of bitmasks: bit u of adj[v] is set iff uv is an edge.

* canon(adj): a canonical form (individualization-refinement, no automorphism pruning). Two graphs
  are isomorphic iff their canonical forms are equal.
* all_graphs(n, cache_dir): every graph on n vertices once, built from the graphs on n - 1
  vertices by adding a vertex with every possible neighbourhood. Cached as JSON per n.
* automorphisms, from_graph6, to_graph6: permutations and graph6 I/O shared by the exact7 census.
* is_connected, has_odd_hole_or_antihole (n <= 8: induced C5, C7 or complement of C7, so for
  n <= 8 "imperfect" is exactly this), atoms (clique-cutset decomposition).
"""
import json, os, itertools


def popcount(x):
    return bin(x).count("1")


def refine(adj, cells):
    """Equitable refinement of an ordered partition, invariant under relabelling."""
    cells = [list(c) for c in cells]
    while True:
        masks = [sum(1 << v for v in c) for c in cells]
        new = []
        changed = False
        for c in cells:
            if len(c) == 1:
                new.append(c)
                continue
            sig = {}
            for v in c:
                s = tuple(popcount(adj[v] & m) for m in masks)
                sig.setdefault(s, []).append(v)
            if len(sig) > 1:
                changed = True
                for s in sorted(sig):
                    new.append(sig[s])
            else:
                new.append(c)
        cells = new
        if not changed:
            return cells


def canon(adj):
    n = len(adj)
    best = [None]

    def code(perm):
        pos = {v: i for i, v in enumerate(perm)}
        rows = []
        for v in perm:
            m = 0
            for u in range(n):
                if adj[v] >> u & 1:
                    m |= 1 << pos[u]
            rows.append(m)
        return tuple(rows)

    def rec(cells):
        cells = refine(adj, cells)
        i = next((k for k, c in enumerate(cells) if len(c) > 1), None)
        if i is None:
            c = code([c[0] for c in cells])
            if best[0] is None or c < best[0]:
                best[0] = c
            return
        for v in cells[i]:
            rest = [u for u in cells[i] if u != v]
            rec(cells[:i] + [[v], rest] + cells[i + 1:])

    rec([list(range(n))])
    return best[0]


def all_graphs(n, cache_dir=None):
    if cache_dir:
        path = os.path.join(cache_dir, f"graphs{n}.json")
        if os.path.exists(path):
            with open(path) as fh:
                return [tuple(g) for g in json.load(fh)]
    if n == 1:
        res = [(0,)]
    else:
        seen = set()
        res = []
        for g in all_graphs(n - 1, cache_dir):
            for S in range(1 << (n - 1)):
                adj = [g[v] | ((S >> v & 1) << (n - 1)) for v in range(n - 1)] + [S]
                c = canon(adj)
                if c not in seen:
                    seen.add(c)
                    res.append(c)
        res.sort()
    if cache_dir:
        os.makedirs(cache_dir, exist_ok=True)
        with open(os.path.join(cache_dir, f"graphs{n}.json"), "w") as fh:
            json.dump([list(g) for g in res], fh)
    return res


def is_connected(adj, mask=None):
    n = len(adj)
    if mask is None:
        mask = (1 << n) - 1
    if mask == 0:
        return True
    start = (mask & -mask).bit_length() - 1
    seen = 1 << start
    frontier = seen
    while frontier:
        v = (frontier & -frontier).bit_length() - 1
        frontier &= frontier - 1
        nb = adj[v] & mask & ~seen
        seen |= nb
        frontier |= nb
    return seen == mask


def is_induced_cycle(adj, verts):
    m = sum(1 << v for v in verts)
    return all(popcount(adj[v] & m) == 2 for v in verts) and is_connected(adj, m)


def has_odd_hole_or_antihole(adj):
    """Induced odd cycle of length >= 5 or its complement, sizes up to n (exact for any n, but
    only lengths 5, 7, 9, ... up to n are tried)."""
    n = len(adj)
    full = (1 << n) - 1
    cadj = [(~adj[v]) & full & ~(1 << v) for v in range(n)]
    for k in range(5, n + 1, 2):
        for vs in itertools.combinations(range(n), k):
            if is_induced_cycle(adj, vs) or (k >= 7 and is_induced_cycle(cadj, vs)):
                return True
    return False


def is_clique(adj, mask):
    vs = [v for v in range(len(adj)) if mask >> v & 1]
    return all(adj[u] >> v & 1 for u, v in itertools.combinations(vs, 2))


def components(adj, mask):
    comps = []
    while mask:
        start = (mask & -mask).bit_length() - 1
        seen = 1 << start
        frontier = seen
        while frontier:
            v = (frontier & -frontier).bit_length() - 1
            frontier &= frontier - 1
            nb = adj[v] & mask & ~seen
            seen |= nb
            frontier |= nb
        comps.append(seen)
        mask &= ~seen
    return comps


def atoms(adj, mask=None):
    """Clique-cutset decomposition: the vertex sets (bitmasks) of the atoms of G[mask]."""
    n = len(adj)
    if mask is None:
        mask = (1 << n) - 1
    vs = [v for v in range(n) if mask >> v & 1]
    # smallest clique cutsets first (the empty set handles disconnected graphs)
    for k in range(0, len(vs) - 1):
        for Q in itertools.combinations(vs, k):
            q = sum(1 << v for v in Q)
            if not is_clique(adj, q):
                continue
            comps = components(adj, mask & ~q)
            if len(comps) > 1:
                res = []
                for c in comps:
                    res.extend(atoms(adj, c | q))
                return res
    return [mask]


def induced(adj, mask):
    vs = [v for v in range(len(adj)) if mask >> v & 1]
    pos = {v: i for i, v in enumerate(vs)}
    return tuple(sum(1 << pos[u] for u in vs if adj[v] >> u & 1) for v in vs)


def automorphisms(adj):
    """All automorphisms of the graph (backtracking; fine for n <= 10)."""
    n = len(adj)
    deg = [popcount(x) for x in adj]
    out = []
    p = [-1] * n
    used = [False] * n

    def bt(v):
        if v == n:
            out.append(tuple(p))
            return
        for u in range(n):
            if used[u] or deg[u] != deg[v]:
                continue
            if all((adj[v] >> w & 1) == (adj[u] >> p[w] & 1) for w in range(v)):
                p[v] = u
                used[u] = True
                bt(v + 1)
                used[u] = False
        p[v] = -1

    bt(0)
    return out


def from_graph6(s):
    """Adjacency bitmasks of a graph6 line (nauty's geng output; n <= 62)."""
    s = s.strip()
    n = ord(s[0]) - 63
    bits = []
    for ch in s[1:]:
        x = ord(ch) - 63
        bits.extend((x >> (5 - t)) & 1 for t in range(6))
    adj = [0] * n
    k = 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return tuple(adj)


def to_graph6(adj):
    n = len(adj)
    bits = [(adj[i] >> j) & 1 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    return chr(n + 63) + "".join(chr(63 + sum(b << (5 - t) for t, b in enumerate(bits[k:k + 6])))
                                 for k in range(0, len(bits), 6))
