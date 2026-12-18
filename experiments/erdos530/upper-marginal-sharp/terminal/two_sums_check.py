"""Exact checks for TWO_SUMS.md: graphs with edges u+v in {s1,s2} or |u-v| = d.

Part 1 enumerates every edge subset of the {s1,s2,d} support graph on the window
{0,...,N-1}, up to isomorphism (closure of the support graphs under single-edge
deletion, deduplicated by canonical form). Each subgraph is split at clique cutsets,
and each distinct atom is certified h-perfect by exact cube clipping with its maximal
clique and induced odd-hole rows (exact7/verify_facets.verify_graph).

Part 2 checks the full support graph (hence every induced subgraph, by heredity) on
larger windows.

Part 3 runs the negative controls (REALIZE's two-pair W5 and a {s1,d1,d2} graph).

Part 4 checks the parity formula of TWO_SUMS.md section 3 on every cycle basis element of
the full support graphs: the parity of a cycle equals the parity of its grid holonomy.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

SHARP = Path(__file__).resolve().parents[1]
CENSUS = SHARP.parent / "terminal-census"
sys.path[:0] = [str(SHARP / "search"), str(SHARP / "exact7"), str(CENSUS)]
from census import check_point, holes, max_cliques
from graphs import atoms, canon, induced
from verify_facets import verify_graph


def support(N, s1, s2, d):
    """Allowed pairs on {0,...,N-1}: u+v in {s1,s2} or v-u = d."""
    return [(u, v) for u, v in combinations(range(N), 2)
            if u + v in (s1, s2) or v - u == d]


def masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def neighbour_sets(adj):
    return {v: {u for u in range(len(adj)) if m >> u & 1} for v, m in enumerate(adj)}


def relaxation_rows(adj):
    vs = range(len(adj))
    nb = neighbour_sets(adj)
    rows = [(tuple(-int(u == v) for u in vs), 0) for v in vs]
    for q in max_cliques(vs, nb):
        rows.append((tuple(int(v in q) for v in vs), 1))
    for c in holes(vs, nb, len(adj)):
        if len(c) % 2:
            rows.append((tuple(int(v in c) for v in vs), len(c) // 2))
    return rows


def strip_isolated(adj):
    keep = sum(1 << v for v in range(len(adj)) if adj[v])
    return induced(adj, keep)


def edge_list(adj):
    return [(u, v) for v in range(len(adj)) for u in range(v) if adj[v] >> u & 1]


def parameters(N, dmax):
    """(s1,s2,d) with s1<s2 sums of two distinct sites, up to the reflection v -> N-1-v.
    d = N stands for 'no difference edge' (any d >= N gives the same support)."""
    top = 2 * N - 3
    out = []
    for s1, s2 in combinations(range(1, top + 1), 2):
        r1, r2 = 2 * (N - 1) - s2, 2 * (N - 1) - s1
        if (r1, r2) < (s1, s2):
            continue
        for d in list(range(1, dmax + 1)) + [N]:
            out.append((s1, s2, d))
    return out


def subgraph_closure(N, dmax, log):
    """All edge subsets of all support graphs, up to isomorphism (isolated vertices removed)."""
    seen = set()
    hosts = Counter()
    frontier = []
    for s1, s2, d in parameters(N, dmax):
        host = canon(strip_isolated(masks(N, support(N, s1, s2, d))))
        hosts[host] += 1
        if host not in seen:
            seen.add(host)
            frontier.append(host)
    log(f"N={N}: {len(parameters(N, dmax))} parameter triples (d<={dmax} or none), "
        f"{len(hosts)} distinct support graphs up to isomorphism")
    while frontier:
        nxt = []
        for g in frontier:
            for u, v in edge_list(g):
                h = list(g)
                h[u] &= ~(1 << v)
                h[v] &= ~(1 << u)
                h = strip_isolated(tuple(h))
                if not h:
                    continue
                c = canon(h)
                if c not in seen:
                    seen.add(c)
                    nxt.append(c)
        frontier = nxt
    return seen


def part1(N, dmax, log):
    graphs = subgraph_closure(N, dmax, log)
    canon_atom = cache(canon)
    atom_classes = set()
    for g in graphs:
        for a in atoms(g):
            if a & (a - 1):  # at least two vertices
                atom_classes.add(canon_atom(induced(g, a)))
    by_order = Counter(len(a) for a in atom_classes)
    stable = 0
    for a in sorted(atom_classes, key=lambda a: (len(a), a)):
        stable += verify_graph(a, relaxation_rows(a))
    log(f"N={N}: {len(graphs)} nonempty subgraphs up to isomorphism, "
        f"{len(atom_classes)} atom classes on >=2 vertices, by order {sorted(by_order.items())}")
    log(f"N={N}: exact cube clipping recovered exactly the {stable} stable-set indicators "
        f"of these atom classes; every edge subset is h-perfect")


def part2(Ns, log):
    for N in Ns:
        hosts = {}
        for s1, s2, d in parameters(N, N - 1):
            adj = strip_isolated(masks(N, support(N, s1, s2, d)))
            hosts.setdefault(canon(adj), (s1, s2, d))
        canon_atom = cache(canon)
        atom_classes = set()
        for g in hosts:
            for a in atoms(g):
                if a & (a - 1):
                    atom_classes.add(canon_atom(induced(g, a)))
        stable = sum(verify_graph(a, relaxation_rows(a)) for a in sorted(atom_classes))
        log(f"full support graphs on N={N}: {len(hosts)} classes, {len(atom_classes)} atom classes, "
            f"max atom order {max(map(len, atom_classes))}, {stable} stable-set indicators "
            f"recovered; all h-perfect (so is every induced subgraph)")


CONTROLS = [
    # (name, edges, sites, sums, differences, certificate x, weights): REALIZE.md / realize.log
    ("M3 = W5, (b) witness", [(0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)],
     (5, 1, 6, 4, 2, 3), (9, 7), (2, 1),
     (Fraction(2, 5),) * 5 + (Fraction(1, 5),), (3, 3, 3, 3, 3, 5)),
    ("M1, (b_s1) witness", [(0, 3), (0, 4), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 5), (4, 5)],
     (6, 5, 3, 1, 4, 2), (7,), (2, 1),
     (Fraction(2, 3),) + (Fraction(1, 3),) * 5, (3,) * 6),
]


def part3(log):
    for name, edges, sites, sums, diffs, x, w in CONTROLS:
        lab = [(sites[u], sites[v]) for u, v in edges]
        assert all(u + v in sums or abs(u - v) in diffs for u, v in lab)
        used_s = {u + v for u, v in lab} & set(sums)
        used_d = {abs(u - v) for u, v in lab} & set(diffs)
        assert used_s == set(sums) and used_d == set(diffs)
        nb = {v: set() for v in sites}
        for u, v in lab:
            nb[u].add(v)
            nb[v].add(u)
        xs = dict(zip(sites, x))
        ws = dict(zip(sites, w))
        value, alpha = check_point(set(sites), nb, xs, ws)
        log(f"control {name}: sites {sites}, sums {sums}, differences {diffs}; x satisfies every "
            f"clique and odd-hole row, w.x = {value} > alpha_w = {alpha}: NOT h-perfect, as expected")
        # It must fall outside the TWO_SUMS family: it uses two differences.
        assert len(used_d) == 2


def lift_window(N, s1, s2, d):
    """Grid lifts of the full support graph (TWO_SUMS.md section 2): per vertex a point z
    with lam(z) = f(v) = 2v - s1, and per oriented edge the grid step it lifts to."""
    delta = s2 - s1
    g = gcd(d, abs(delta))
    D, E = delta // g, d // g
    f = [2 * v - s1 for v in range(N)]
    edges = support(N, s1, s2, d)
    nb = {v: [] for v in range(N)}
    for u, v in edges:
        nb[u].append(v)
        nb[v].append(u)
    lift, base = {}, {}

    def lam(f0, z):
        i, j = z
        k, odd = divmod(j, 2)
        val = f0 + 2 * d * i + 2 * delta * k
        return -val if odd else val

    def step(u, z, w):
        """Endpoint of the lifted edge u -> w that starts at the lift z of u."""
        f0 = base[u]
        i, j = z
        horizontal = abs(f[u] - f[w]) == 2 * d   # an edge that is both kinds counts as horizontal
        cands = [(i + 1, j), (i - 1, j)] if horizontal else [(i, j + 1), (i, j - 1)]
        hit = [c for c in cands if lam(f0, c) == f[w]]
        assert len(hit) == 1
        return hit[0]

    for r in range(N):
        if r in lift:
            continue
        lift[r], base[r] = (0, 0), f[r]
        stack = [r]
        while stack:
            u = stack.pop()
            for w in nb[u]:
                if w not in lift:
                    base[w] = base[u]
                    lift[w] = step(u, lift[u], w)
                    stack.append(w)
    return nb, lift, step, (D, -2 * E)


def simple_cycles(nb):
    """Every simple cycle of length >= 3 once (least vertex first, one orientation)."""
    out = []
    for s in sorted(nb):
        stack = [(s, (s,))]
        while stack:
            v, path = stack.pop()
            for w in nb[v]:
                if w == s and len(path) >= 3 and path[1] < path[-1]:
                    out.append(path)
                elif w > s and w not in path:
                    stack.append((w, path + (w,)))
    return out


def part4(Ns, log):
    """Holonomy of every simple cycle of every full support graph: a translation by nT
    only for |n| <= 1, and length parity equal to the grid parity of the holonomy."""
    for N in Ns:
        kinds = Counter()
        ncyc = 0
        for s1, s2, d in parameters(N, N - 1):
            if d >= N:
                continue
            nb, lift, step, T = lift_window(N, s1, s2, d)
            for cyc in simple_cycles(nb):
                ncyc += 1
                z0 = z = lift[cyc[0]]
                for a, b in zip(cyc, cyc[1:] + cyc[:1]):
                    z = step(a, z, b)
                di, dj = z[0] - z0[0], z[1] - z0[1]
                assert (di + dj - len(cyc)) % 2 == 0
                if dj % 2 == 0:
                    n = dj // T[1]
                    assert (di, dj) == (n * T[0], n * T[1])
                    assert abs(n) <= 1, (s1, s2, d, cyc, n)
                    kinds["translation", abs(n), len(cyc) % 2] += 1
                else:
                    kinds["half-turn", len(cyc) % 2] += 1
        log(f"N={N}: {ncyc} simple cycles in the full support graphs (all d <= {N - 1}); holonomy "
            f"counts {sorted(kinds.items())}; no translation by 2T or more")


SUBSET_WINDOWS = (9, 10)
FULL_WINDOWS = (11, 12)
CYCLE_WINDOWS = (9, 12, 16, 20)


def main():
    """Default: the logged run. With arguments N..., only part 1 on those windows."""
    def log(s):
        print(s, flush=True)

    if sys.argv[1:]:
        for N in map(int, sys.argv[1:]):
            part1(N, N - 1, log)
        return
    log("# Part 4 (negative controls), see TWO_SUMS.md section 8 item 4")
    part3(log)
    log("# Part 3 (holonomy of simple cycles of full support graphs)")
    part4(CYCLE_WINDOWS, log)
    log("# Part 1 (every edge subset)")
    for N in SUBSET_WINDOWS:
        part1(N, N - 1, log)
    log("# Part 2 (full support graphs, hence all induced subgraphs)")
    part2(FULL_WINDOWS, log)
    log("All checks passed.")


if __name__ == "__main__":
    main()
