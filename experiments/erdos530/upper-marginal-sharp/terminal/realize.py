"""Which minimal non-h-perfect graphs on at most eight vertices can two recorded pairs,
or three edge lengths, realize as an edge subset of integer sites?

Part 1 lists the vertex-minimal non-h-perfect graphs on n <= 8 vertices up to isomorphism.
Every graph comes from search/graphs.all_graphs. A graph is h-perfect iff every vertex-deleted
subgraph is h-perfect and exact cube clipping of its relaxation (x >= 0, maximal cliques,
induced odd holes) yields only stable-set indicators. Each minimal graph gets a Fraction
certificate (x, w) checked by census.check_point.

Part 2 decides realizability by edge labels. Each edge uv gets a label: a sum s_j
(p_u + p_v = s_j) or a signed difference (p_v - p_u = +-d_j). A spanning tree writes every
site as an integer linear form in (p_root, s_1, ..., d_1, ...). Each further edge adds one
linear relation. H is realizable iff some labelling leaves all of the forms p_u - p_v, s_j,
d_j, s_i - s_j and d_i -+ d_j nonzero on the solution space, i.e. none lies in the span of
the relations (a vector space over Q is not a finite union of proper subspaces). Parameter
renaming and the sign of each d_j are fixed by first use. A realizable H gets an integer
witness whose edges are recomputed from the sites; an unrealizable H gets the node count
of the exhaustive search. Stdlib only, exact integer/Fraction arithmetic throughout.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

SHARP = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(SHARP / "search"), str(SHARP.parent / "terminal-census")]
from census import alpha_w, check_point, holes, max_cliques
from graphs import (all_graphs, canon, from_graph6, has_odd_hole_or_antihole, induced,
                    is_connected, popcount, to_graph6)

A000088 = [1, 2, 4, 11, 34, 156, 1044, 12346]


# ---------------------------------------------------------------- part 1: h-perfection

def nbrs(adj):
    return {v: {u for u in range(len(adj)) if adj[v] >> u & 1} for v in range(len(adj))}


def relaxation_rows(adj):
    n = len(adj)
    vs, nb = range(n), nbrs(adj)
    rows = [(tuple(-int(u == v) for u in vs), 0) for v in vs]
    for K in max_cliques(vs, nb):
        rows.append((tuple(int(v in K) for v in vs), 1))
    for C in holes(vs, nb, n):
        if len(C) % 2:
            rows.append((tuple(int(v in C) for v in vs), len(C) // 2))
    return rows


def clip(n, rows):
    """Vertices (p_1..p_n, d) = p/d of the unit cube cut by rows; the loop of
    exact7/verify_facets.verify_graph, returning the vertices instead of asserting."""
    units = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    vertices = {p + (1,): sum(1 << (2 * i + p[i]) for i in range(n))
                for p in product((0, 1), repeat=n)}
    normals = [unit for unit in units for _ in range(2)]
    rank_cache = {}

    def rank(indices):
        if indices in rank_cache:
            return rank_cache[indices]
        mat = [list(map(Fraction, normal)) for j, normal in enumerate(normals)
               if indices >> j & 1]
        r = 0
        for col in range(n):
            pivot = next((i for i in range(r, len(mat)) if mat[i][col]), None)
            if pivot is None:
                continue
            mat[r], mat[pivot] = mat[pivot], mat[r]
            for i in range(r + 1, len(mat)):
                if mat[i][col]:
                    c = mat[i][col] / mat[r][col]
                    mat[i] = [a - c * b for a, b in zip(mat[i], mat[r])]
            r += 1
        rank_cache[indices] = r
        return r

    for w, b in sorted(set(rows), key=lambda row: (-sum(row[0]), row)):
        if b == 0:
            continue
        heights = {p: sum(x * y for x, y in zip(w, p)) - b * p[-1] for p in vertices}
        outside = [p for p in vertices if heights[p] > 0]
        if not outside:
            continue
        inside = [p for p in vertices if heights[p] < 0]
        tag = 1 << len(normals)
        normals.append(w)
        new = {p: tight | (tag if heights[p] == 0 else 0) for p, tight in vertices.items()
               if heights[p] <= 0}
        for p in outside:
            for q in inside:
                common = vertices[p] & vertices[q]
                if common.bit_count() < n - 1 or rank(common) != n - 1:
                    continue
                cross = tuple(heights[p] * y - heights[q] * x for x, y in zip(p, q))
                d = gcd(*cross)
                point = tuple(x // d for x in cross)
                assert point[-1] > 0
                new[point] = common | tag
        vertices = new
    return set(vertices)


def stable_indicators(adj):
    n = len(adj)
    return {tuple(s >> i & 1 for i in range(n)) + (1,) for s in range(1 << n)
            if all(not (s >> i & 1 and adj[i] & s) for i in range(n))}


def certificate(adj, rows, point):
    """x = point; w = sum of the clique/hole rows tight at x. For a full-support vertex
    the tight rows determine x, so every stable set falls short of w.x."""
    n = len(adj)
    x = {v: Fraction(point[v], point[-1]) for v in range(n)}
    assert all(x[v] > 0 for v in range(n)), "fractional vertex without full support"
    w = [0] * n
    for a, b in rows:
        if b > 0 and sum(a[v] * x[v] for v in range(n)) == b:
            w = [wi + ai for wi, ai in zip(w, a)]
    wd = dict(enumerate(w))
    val, alpha = check_point(range(n), nbrs(adj), x, wd)
    return x, w, val, alpha


def census_minimal(log):
    status = {}          # canonical adjacency -> h-perfect?
    minimal = []
    stats = []
    for n in range(1, 9):
        graphs = all_graphs(n)
        assert len(graphs) == A000088[n - 1]
        t0 = time.process_time()
        clipped = perfect = nonh = 0
        for g in graphs:
            if n > 1 and not all(status[canon(induced(g, ((1 << n) - 1) & ~(1 << v)))]
                                 for v in range(n)):
                status[g] = False
                nonh += 1
                continue
            rows = relaxation_rows(g)
            verts = clip(n, rows)
            clipped += 1
            stable = stable_indicators(g)
            assert stable <= verts
            if verts == stable:
                status[g] = True
                if not has_odd_hole_or_antihole(g):
                    perfect += 1
                continue
            status[g] = False
            nonh += 1
            assert has_odd_hole_or_antihole(g), "a perfect graph failed h-perfection"
            frac = sorted(verts - stable)
            assert all(all(p[:-1]) for p in frac), "minimal graph: full support expected"
            x, w, val, alpha = certificate(g, rows, frac[0])
            minimal.append(dict(adj=g, g6=to_graph6(g), n=n, m=sum(map(popcount, g)) // 2,
                                nfrac=len(frac), x=x, w=w, val=val, alpha=alpha))
        stats.append((n, len(graphs), clipped, nonh, sum(1 for r in minimal if r["n"] == n),
                      round(time.process_time() - t0, 1)))
    log("## Part 1: minimal non-h-perfect graphs on n <= 8 vertices")
    log("n | graphs (A000088) | clipped | non-h-perfect | minimal")
    for row in stats:
        log(" | ".join(map(str, row[:5])))
    log(f"Perfect graphs among the clipped ones: all h-perfect (asserted).")
    for k, r in enumerate(minimal, 1):
        r["name"] = f"M{k}"
        g = r["adj"]
        edges = [(u, v) for u, v in combinations(range(r["n"]), 2) if g[u] >> v & 1]
        log(f"{r['name']}: g6 {r['g6']}  n={r['n']} m={r['m']}  fractional vertices "
            f"{r['nfrac']}  edges {edges}")
        xs = ",".join(str(r["x"][v]) for v in range(r["n"]))
        log(f"    certificate x=({xs})  w={tuple(r['w'])}  w.x={r['val']} > alpha_w={r['alpha']}")
    return minimal, stats


# ---------------------------------------------------------------- part 2: realizability

class Span:
    """Row space over Q, kept in reduced echelon form."""

    def __init__(self, dim, rows=()):
        self.dim, self.rows = dim, list(rows)        # list of (pivot, Fraction vector)

    def reduce(self, vec):
        vec = list(map(Fraction, vec))
        for piv, row in self.rows:
            if vec[piv]:
                c = vec[piv]
                vec = [a - c * b for a, b in zip(vec, row)]
        return vec

    def contains(self, vec):
        return not any(self.reduce(vec))

    def add(self, vec):
        vec = self.reduce(vec)
        piv = next((i for i, a in enumerate(vec) if a), None)
        if piv is None:
            return None
        vec = [a / vec[piv] for a in vec]
        rows = []
        for p, row in self.rows:
            if row[piv]:
                c = row[piv]
                row = [a - c * b for a, b in zip(row, vec)]
            rows.append((p, row))
        rows.append((piv, vec))
        return Span(self.dim, rows)

    def null_basis(self):
        pivots = {p: row for p, row in self.rows}
        basis = []
        for free in range(self.dim):
            if free in pivots:
                continue
            v = [Fraction(0)] * self.dim
            v[free] = Fraction(1)
            for p, row in pivots.items():
                v[p] = -row[free]
            basis.append(v)
        return basis


class Mode:
    """S sums and D differences; variables (p_root, s_1..s_S, d_1..d_D)."""

    def __init__(self, name, S, D):
        self.name, self.S, self.D = name, S, D
        self.dim = 1 + S + D

    def e(self, i):
        return tuple(int(j == i) for j in range(self.dim))

    def svar(self, j):
        return 1 + j

    def dvar(self, j):
        return 1 + self.S + j

    def param_forms(self):
        forms = []
        for j in range(self.S):
            forms.append(self.e(self.svar(j)))
        for i, j in combinations(range(self.S), 2):
            forms.append(tuple(a - b for a, b in zip(self.e(self.svar(i)), self.e(self.svar(j)))))
        for j in range(self.D):
            forms.append(self.e(self.dvar(j)))
        for i, j in combinations(range(self.D), 2):
            for sg in (1, -1):
                forms.append(tuple(a - sg * b for a, b in
                                   zip(self.e(self.dvar(i)), self.e(self.dvar(j)))))
        return forms

    def labels(self, used_s, used_d):
        out = [("s", j, 0) for j in range(used_s)]
        if used_s < self.S:
            out.append(("s", used_s, 0))
        out += [("d", j, sg) for j in range(used_d) for sg in (1, -1)]
        if used_d < self.D:
            out.append(("d", used_d, 1))
        return out


def edge_order(adj):
    """BFS from 0: each new vertex arrives by a tree edge, followed by its back edges."""
    n = len(adj)
    order, parent, seen = [0], {}, {0}
    i = 0
    while i < len(order):
        u = order[i]
        for v in range(n):
            if adj[u] >> v & 1 and v not in seen:
                seen.add(v)
                parent[v] = u
                order.append(v)
        i += 1
    assert len(order) == n, "graph must be connected"
    steps = []
    placed = [0]
    for v in order[1:]:
        steps.append(("tree", parent[v], v))
        for u in placed:
            if u != parent[v] and adj[u] >> v & 1:
                steps.append(("back", u, v))
        placed.append(v)
    assert len(steps) == sum(map(popcount, adj)) // 2
    return steps


def search(adj, mode, first_only=True):
    """Exhaustive labelled search; returns (witness labelling or None, nodes, pruned)."""
    steps = edge_order(adj)
    pforms = mode.param_forms()
    nodes = pruned = 0
    found = []

    def bad(span, pos, placed):
        if any(span.contains(f) for f in pforms):
            return True
        return any(span.contains(tuple(a - b for a, b in zip(pos[u], pos[v])))
                   for u, v in combinations(placed, 2))

    def rec(k, span, pos, placed, used_s, used_d, labels):
        nonlocal nodes, pruned
        nodes += 1
        if k == len(steps):
            found.append((list(labels), span, dict(pos)))
            return first_only
        kind, u, v = steps[k]
        for lab in mode.labels(used_s, used_d):
            t, j, sg = lab
            ns = used_s + (t == "s" and j == used_s)
            nd = used_d + (t == "d" and j == used_d)
            if t == "s":
                var = mode.e(mode.svar(j))
            else:
                var = tuple(sg * a for a in mode.e(mode.dvar(j)))
            labels.append(lab)
            if kind == "tree":
                if t == "s":
                    pv = tuple(a - b for a, b in zip(var, pos[u]))
                else:
                    pv = tuple(a + b for a, b in zip(pos[u], var))
                pos[v] = pv
                ok = not any(span.contains(tuple(a - b for a, b in zip(pv, pos[w])))
                             for w in placed)
                if ok:
                    if rec(k + 1, span, pos, placed + [v], ns, nd, labels):
                        return True
                else:
                    pruned += 1
                del pos[v]
            else:
                if t == "s":
                    rel = tuple(a + b - c for a, b, c in zip(pos[u], pos[v], var))
                else:
                    rel = tuple(b - a - c for a, b, c in zip(pos[u], pos[v], var))
                new = span.add(rel)
                if new is None:
                    new = span
                if new is span or not bad(new, pos, placed):
                    if rec(k + 1, new, pos, placed, ns, nd, labels):
                        return True
                else:
                    pruned += 1
            labels.pop()
        return False

    start = {0: mode.e(0)}
    if not (mode.S == 0 and mode.D == 0):
        span0 = Span(mode.dim)
        assert not any(span0.contains(f) for f in pforms)
        rec(0, span0, start, [0], 0, 0, [])
    return (found[0] if found else None), nodes, pruned


def witness(adj, mode, found):
    """Integer sites and parameters from a generic point of the solution space."""
    labels, span, pos = found
    n = len(adj)
    basis = span.null_basis()
    forms = mode.param_forms() + [tuple(a - b for a, b in zip(pos[u], pos[v]))
                                  for u, v in combinations(range(n), 2)]
    for c in product(range(1, 8), repeat=len(basis)):
        x = [sum(ci * b[i] for ci, b in zip(c, basis)) for i in range(mode.dim)]
        if all(sum(f_i * x_i for f_i, x_i in zip(f, x)) != 0 for f in forms):
            break
    else:
        raise AssertionError("no generic point found")
    den = lcm(*(xi.denominator for xi in x))
    x = [int(xi * den) for xi in x]
    g = gcd(*x)
    x = [xi // g for xi in x]
    sites = [sum(a * b for a, b in zip(pos[v], x)) for v in range(n)]
    shift = 1 - min(sites)                     # translate: sites >= 1, sums move by 2*shift
    sites = [p + shift for p in sites]
    sums = [x[mode.svar(j)] + 2 * shift for j in range(mode.S)]
    diffs = [abs(x[mode.dvar(j)]) for j in range(mode.D)]
    used = sorted({(t, j) for t, j, _ in labels})
    sums = [s for j, s in enumerate(sums) if ("s", j) in used]
    diffs = [d for j, d in enumerate(diffs) if ("d", j) in used]
    verify(adj, sites, sums, diffs)
    return sites, sums, diffs, used


def verify(adj, sites, sums, diffs):
    n = len(adj)
    assert len(set(sites)) == n
    assert len(set(sums)) == len(sums) and len(set(diffs)) == len(diffs)
    assert all(d > 0 for d in diffs)
    for u, v in combinations(range(n), 2):
        if adj[u] >> v & 1:
            assert sites[u] + sites[v] in sums or abs(sites[u] - sites[v]) in diffs, (u, v)


def brute(adj, mode):
    """Independent check for small graphs: every labelling of every edge (no symmetry, no
    pruning), solved as one linear system in (p_0..p_{n-1}, s, d)."""
    n = len(adj)
    edges = [(u, v) for u, v in combinations(range(n), 2) if adj[u] >> v & 1]
    dim = n + mode.S + mode.D
    def e(i):
        return [int(j == i) for j in range(dim)]
    alph = [("s", j, 0) for j in range(mode.S)] + [("d", j, sg) for j in range(mode.D)
                                                   for sg in (1, -1)]
    forms = [[a - b for a, b in zip(e(u), e(v))] for u, v in combinations(range(n), 2)]
    S0, D0 = n, n + mode.S
    forms += [e(S0 + j) for j in range(mode.S)]
    forms += [[a - b for a, b in zip(e(S0 + i), e(S0 + j))] for i, j in combinations(range(mode.S), 2)]
    forms += [e(D0 + j) for j in range(mode.D)]
    forms += [[a - sg * b for a, b in zip(e(D0 + i), e(D0 + j))]
              for i, j in combinations(range(mode.D), 2) for sg in (1, -1)]
    count = 0
    for labs in product(alph, repeat=len(edges)):
        count += 1
        span = Span(dim)
        for (u, v), (t, j, sg) in zip(edges, labs):
            if t == "s":
                rel = [a + b - c for a, b, c in zip(e(u), e(v), e(S0 + j))]
            else:
                rel = [b - a - sg * c for a, b, c in zip(e(u), e(v), e(D0 + j))]
            span = span.add(rel) or span
        if not any(span.contains(f) for f in forms):
            return True, count
    return False, count


def box_search(adj, mode, N):
    """Independent bounded check: integer sites in [1, N], placed in BFS order; each edge
    needs its sum among <= S values or its |difference| among <= D values."""
    n = len(adj)
    order = [0] + [v for kind, _, v in edge_order(adj) if kind == "tree"]
    placed = {}

    def rec(i, sums, diffs):
        if i == n:
            return dict(placed), sorted(sums), sorted(diffs)
        v = order[i]
        nb = [u for u in placed if adj[u] >> v & 1]
        taken = set(placed.values())
        for p in range(1, N + 1):
            if p not in taken:
                res = cover(i, v, p, nb, sums, diffs)
                if res:
                    return res
        return None

    def cover(i, v, p, nb, sums, diffs):
        todo = [u for u in nb if not (placed[u] + p in sums or abs(placed[u] - p) in diffs)]
        if not todo:
            placed[v] = p
            res = rec(i + 1, sums, diffs)
            del placed[v]
            return res
        q = placed[todo[0]]
        if len(sums) < mode.S:
            res = cover(i, v, p, nb, sums | {q + p}, diffs)
            if res:
                return res
        if len(diffs) < mode.D:
            return cover(i, v, p, nb, sums, diffs | {abs(q - p)})
        return None

    return rec(0, frozenset(), frozenset())


MODES = {
    "a": Mode("(a) three lengths d1,d2,d3", 0, 3),
    "b": Mode("(b) two pairs s1,s2,d1,d2", 2, 2),
    "b_s1": Mode("(b) with one sum s1,d1,d2", 1, 2),
    "b_d1": Mode("(b) with one difference s1,s2,d1", 2, 1),
    "one_pair": Mode("one pair s1,d1", 1, 1),
    "two_lengths": Mode("two lengths d1,d2", 0, 2),
}


def realize_one(adj, key):
    found, nodes, pruned = search(adj, MODES[key])
    if found is None:
        return f"{key}: NOT realizable (exhaustive: {nodes} search nodes, {pruned} pruned)"
    sites, sums, diffs, used = witness(adj, MODES[key], found)
    labs = "".join(f"{t}{j + 1}" for t, j in used)
    return (f"{key}: realizable, labels used {labs}; sites {sites}, sums {sums}, "
            f"differences {diffs} ({nodes} nodes to first witness)")


def realizability(minimal, log):
    log("")
    log("## Part 2: realizability of each minimal graph as an edge subset")
    summary = []
    for r in minimal:
        adj = r["adj"]
        log(f"{r['name']} ({r['g6']}, n={r['n']}, m={r['m']}):")
        verdicts = {}
        for key in ("a", "b", "b_s1", "b_d1", "one_pair", "two_lengths"):
            line = realize_one(adj, key)
            verdicts[key] = "NOT" not in line
            log("    " + line)
        assert not verdicts["one_pair"] and not verdicts["two_lengths"]
        summary.append((r["name"], r["g6"], verdicts))
    return summary


def controls(minimal, log):
    log("")
    log("## Controls")
    names = {r["adj"]: r["name"] for r in minimal}
    known = {"W5": [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] + [(5, v) for v in range(5)],
             "complement of C7": [(u, v) for u, v in combinations(range(7), 2)
                                  if (v - u) % 7 not in (1, 6)],
             "W7": [(v, (v + 1) % 7) for v in range(7)] + [(7, v) for v in range(7)]}
    for label, edges in known.items():
        n = 1 + max(max(e) for e in edges)
        g = [0] * n
        for u, v in edges:
            g[u] |= 1 << v
            g[v] |= 1 << u
        log(f"{label} is {names[canon(tuple(g))]} in the list.")
    # S1 from cx-north-wren 49928: graph6 H`?I\_{ , sites in S1 order, pairs (7,11),(0,2).
    s1 = from_graph6("H`?I\\_{")
    sites = [15, -13, 1, 5, -5, -7, -9, 3, -3]
    verify(s1, sites, [18, 2], [4, 2])
    log(f"S1 = H`?I\\_{{ : sites {sites} realize it with sums 18,2 and differences 4,2 "
        f"(recomputed).")
    # 49928's point: 1/2 on the singleton fibres (0),(1),(6),(8),(7), 1/4 on (4,5),(2,3).
    x = {v: Fraction(1, 4) if v in (2, 3, 4, 5) else Fraction(1, 2) for v in range(9)}
    val, alpha = check_point(range(9), nbrs(s1), x, {v: 1 for v in range(9)})
    rows = relaxation_rows(s1)
    frac = sorted(clip(9, rows) - stable_indicators(s1))
    assert frac
    log(f"S1 is not h-perfect: 49928's point (1/2 on singleton fibres, 1/4 on doubled) "
        f"has unit weight {val} > alpha={alpha}; {len(frac)} fractional vertices.")
    inside = sorted({r["name"] for r in minimal for k in range(6, 9)
                     for vs in combinations(range(9), k)
                     if canon(induced(s1, sum(1 << v for v in vs))) == r["adj"]},
                    key=lambda name: int(name[1:]))
    assert inside
    log(f"S1 is not minimal; its induced subgraphs include {', '.join(inside)}.")
    for key in ("b", "one_pair", "two_lengths", "b_s1", "b_d1", "a"):
        log("    S1 " + realize_one(s1, key))
    assert "NOT" not in realize_one(s1, "b")
    assert "NOT" in realize_one(s1, "one_pair") and "NOT" in realize_one(s1, "two_lengths")
    rim, hub = [0, 1, 4, 5, 3], 2
    w5 = [0] * 6
    for u, v in list(zip(rim, rim[1:] + rim[:1])) + [(hub, v) for v in rim]:
        w5[u] |= 1 << v
        w5[v] |= 1 << u
    verify(w5, list(range(6)), [], [1, 2, 3])
    log("W5 (hub 2, rim 0,1,4,5,3) on sites 0..5 has lengths {1,2,3} (recomputed).")
    for key in ("a", "two_lengths", "one_pair"):
        log("    W5 " + realize_one(tuple(w5), key))
    assert "NOT" not in realize_one(tuple(w5), "a")
    # Brute force agrees with the pruned, symmetry-reduced search on small graphs.
    agree = Counter()
    for n in range(2, 7):
        for g in all_graphs(n):
            m = sum(map(popcount, g)) // 2
            if not is_connected(g) or m > 5:
                continue
            for key in MODES:
                fast = search(g, MODES[key])[0] is not None
                slow, count = brute(g, MODES[key])
                assert fast == slow, (to_graph6(g), key)
                agree[(key, fast)] += 1
    log("Brute force (all labellings, one linear system each) agrees with the search on every "
        "connected graph with n <= 6 and m <= 5 edges: "
        + ", ".join(f"{k} {'yes' if v else 'no'} {c}" for (k, v), c in sorted(agree.items())))


def box_controls(minimal, summary, log, N=16):
    log("")
    log(f"## Independent bounded check: integer sites in [1, {N}]")
    rows = []
    for key in ("a", "b", "b_s1", "b_d1"):
        tally = Counter()
        for r, (name, _, verdict) in zip(minimal, summary):
            res = box_search(r["adj"], MODES[key], N)
            if res:
                sites, sums, diffs = res
                verify(r["adj"], [sites[v] for v in range(r["n"])], sums, diffs)
                assert verdict[key], (name, key)
            tally[(verdict[key], bool(res))] += 1
        log(f"{key}: search yes & found in box {tally[(True, True)]}, search yes & not found "
            f"{tally[(True, False)]}, search no & none in box {tally[(False, False)]}")
        assert tally[(False, True)] == 0


def main():
    out = []

    def log(s):
        print(s, flush=True)
        out.append(s)

    minimal, _ = census_minimal(log)
    summary = realizability(minimal, log)
    controls(minimal, log)
    box_controls(minimal, summary, log)
    log("")
    log("## Summary")
    for name, g6, v in summary:
        need = []
        if v["b"] and not v["b_s1"]:
            need.append("needs both sums")
        if v["b"] and not v["b_d1"]:
            need.append("needs both differences")
        log(f"{name} {g6}: (a) {'yes' if v['a'] else 'no'}, (b) {'yes' if v['b'] else 'no'}"
            + (f" [{', '.join(need)}]" if need else ""))


if __name__ == "__main__":
    main()
