"""Exact checks for THREE_SUMS.md: graphs with edges u+v in {s1,s2,s3}.

Part 1 reproduces the realizability probe of task t-3a50663cb9: each of the 26 minimal
non-h-perfect graphs of realize.log under Mode(3,0), Mode(4,0) and Mode(3,1).

Part 2 is the sharpness control: a four-sum realization of M1 (from part 1), checked not
h-perfect with census.check_point and realize.log's certificate.

Part 3 lifts every simple cycle of every full support graph to the honeycomb (THREE_SUMS.md
section 2) and checks its holonomy: a translation by nT only for |n| <= 1.

Part 4 enumerates every edge subset of the {s1,s2,s3} support graph on {0,...,N-1}, up to
isomorphism (closure under single-edge deletion, canonical forms). Each subgraph is split at
clique cutsets, and each distinct atom is certified h-perfect by exact cube clipping with its
maximal-clique and induced odd-hole rows (exact7/verify_facets.verify_graph).

Part 5 checks the full support graphs (hence every induced subgraph) on larger windows.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
SHARP = HERE.parent
CENSUS = SHARP.parent / "terminal-census"
sys.path[:0] = [str(HERE), str(SHARP / "search"), str(SHARP / "exact7"), str(CENSUS)]
from census import check_point, holes, max_cliques
from graphs import atoms, canon, induced
from realize import Mode, search, witness
from verify_facets import verify_graph


# ---------------------------------------------------------------- shared helpers

def support(N, sums):
    """Allowed pairs on {0,...,N-1}: u+v in sums."""
    return [(u, v) for u, v in combinations(range(N), 2) if u + v in sums]


def masks(n, edges):
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return tuple(adj)


def relaxation_rows(adj):
    vs = range(len(adj))
    nb = {v: {u for u in vs if adj[v] >> u & 1} for v in vs}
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


def parameters(N):
    """Triples s1<s2<s3 of sums of two distinct sites of {0..N-1}, up to v -> N-1-v."""
    top = 2 * N - 3
    out = []
    for t in combinations(range(1, top + 1), 3):
        r = tuple(sorted(2 * (N - 1) - s for s in t))
        if r >= t:
            out.append(t)
    return out


# ---------------------------------------------------------------- parts 1-2: probe, control

def minimal_graphs():
    """The 26 minimal non-h-perfect graphs (n <= 8) with certificates, from realize.log."""
    text = (HERE / "realize.log").read_text().splitlines()
    out = []
    for i, line in enumerate(text):
        m = re.match(r"(M\d+): g6 (\S+)  n=(\d+) m=(\d+) .* edges (\[.*\])$", line)
        if not m:
            continue
        name, g6, n = m.group(1), m.group(2), int(m.group(3))
        edges = [tuple(map(int, e)) for e in re.findall(r"\((\d+), (\d+)\)", m.group(5))]
        assert len(edges) == int(m.group(4))
        c = re.match(r"\s+certificate x=\(([^)]*)\)  w=\(([^)]*)\)  w\.x=(\d+) > alpha_w=(\d+)$",
                     text[i + 1])
        x = tuple(Fraction(t) for t in c.group(1).split(","))
        w = tuple(int(t) for t in c.group(2).split(","))
        out.append(dict(name=name, g6=g6, n=n, edges=edges, adj=masks(n, edges), x=x, w=w))
    assert [r["name"] for r in out] == [f"M{k}" for k in range(1, 27)]
    return out


PROBE_MODES = (Mode("3 sums", 3, 0), Mode("4 sums", 4, 0), Mode("3 sums + 1 difference", 3, 1))


def part1(minimal, log):
    table = {}
    for r in minimal:
        row = []
        for mode in PROBE_MODES:
            found, nodes, _ = search(r["adj"], mode)
            row.append(found is not None)
            if found is not None:
                table.setdefault((r["name"], mode.name), witness(r["adj"], mode, found))
        log(f"{r['name']:>4} {r['g6']:<8} n={r['n']} m={len(r['edges']):>2}: "
            + ", ".join(f"{m.name}: {'yes' if v else 'no'}" for m, v in zip(PROBE_MODES, row)))
        r["probe"] = row
    counts = [sum(r["probe"][k] for r in minimal) for k in range(3)]
    log("realizable counts " + ", ".join(f"{m.name} {c}" for m, c in zip(PROBE_MODES, counts)))
    four = [r["name"] for r in minimal if r["probe"][1]]
    rest = [r["name"] for r in minimal if not r["probe"][2]]
    log(f"four sums realize {four}; three sums + one difference miss {rest}")
    assert counts == [0, 11, 22]
    assert four == ["M1", "M2", "M4", "M7", "M9", "M11", "M12", "M15", "M16", "M17", "M21"]
    assert rest == ["M3", "M5", "M14", "M26"]
    return table


def part2(minimal, table, log):
    r = minimal[0]
    sites, sums, diffs, used = table[("M1", "4 sums")]
    assert diffs == [] and len(sums) == 4
    lab = [(sites[u], sites[v]) for u, v in r["edges"]]
    assert all(a + b in sums for a, b in lab) and {a + b for a, b in lab} == set(sums)
    nb = {v: set() for v in sites}
    for a, b in lab:
        nb[a].add(b)
        nb[b].add(a)
    value, alpha = check_point(set(sites), nb, dict(zip(sites, r["x"])), dict(zip(sites, r["w"])))
    assert value > alpha
    log(f"control M1 ({r['g6']}) with four sums: sites {tuple(sites)}, sums {tuple(sums)}; "
        f"x = {tuple(str(t) for t in r['x'])} satisfies every clique and odd-hole row, "
        f"w = {r['w']}, w.x = {value} > alpha_w = {alpha}: NOT h-perfect")


# ---------------------------------------------------------------- part 3: honeycomb holonomy

def mul(g, h):
    """(A,e)(B,f) = (A + eB, ef) in Z^2 x {+1,-1}, acting by x -> e x + l(A)."""
    (a1, a2), e = g
    (b1, b2), f = h
    return ((a1 + e * b1, a2 + e * b2), e * f)


def inv(g):
    (a1, a2), e = g
    return ((-e * a1, -e * a2), e)


GEN = {0: ((0, 0), -1), 1: ((1, 0), -1), 2: ((0, 1), -1)}   # rho_1, rho_2, rho_3


def lift_window(N, sums):
    """Honeycomb lifts: per vertex a group element g with lam(g) = h(v) = 2v - s1."""
    s1 = sums[0]
    d2, d3 = sums[1] - s1, sums[2] - s1
    h = [2 * v - s1 for v in range(N)]

    def lam(h0, g):
        (a1, a2), e = g
        return e * h0 + 2 * (d2 * a1 + d3 * a2)

    nb = {v: [] for v in range(N)}
    for u, v in support(N, sums):
        nb[u].append(v)
        nb[v].append(u)
    lift, base = {}, {}

    def step(u, g, w):
        i = sums.index(u + w)
        nxt = mul(GEN[i], g)                     # rho_i g
        assert lam(base[u], nxt) == h[w]
        return nxt

    for r in range(N):
        if r in lift:
            continue
        lift[r], base[r] = ((0, 0), 1), h[r]
        stack = [r]
        while stack:
            u = stack.pop()
            for w in nb[u]:
                if w not in lift:
                    base[w] = base[u]
                    lift[w] = step(u, lift[u], w)
                    stack.append(w)
    g0 = gcd(d2, d3)
    return nb, lift, step, lam, base, h, (d3 // g0, -d2 // g0)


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


def part3(Ns, log):
    for N in Ns:
        kinds = Counter()
        ncyc = 0
        for sums in parameters(N):
            nb, lift, step, lam, base, h, T = lift_window(N, sums)
            for cyc in simple_cycles(nb):
                ncyc += 1
                g0 = g = lift[cyc[0]]
                for a, b in zip(cyc, cyc[1:] + cyc[:1]):
                    g = step(a, g, b)
                gam = mul(inv(g0), g)              # g = g0 * gam, gam in the stabiliser of h0
                h0 = base[cyc[0]]                  # the component root's value
                assert lam(h0, g) == lam(h0, g0) == h[cyc[0]] and lam(h0, gam) == h0
                (a1, a2), e = gam
                assert (e == 1) == (len(cyc) % 2 == 0)
                if e == 1:
                    n = a1 // T[0] if T[0] else a2 // T[1]
                    assert (a1, a2) == (n * T[0], n * T[1])
                    assert abs(n) <= 1, (sums, cyc, n)
                    kinds["translation", abs(n)] += 1
                else:
                    kinds["half-turn", 1] += 1
        log(f"N={N}: {ncyc} simple cycles in the full support graphs; holonomy counts "
            f"{sorted(kinds.items())}; odd cycles exactly the half-turns; no translation by 2T")


# ---------------------------------------------------------------- parts 4-5: h-perfection

def subgraph_closure(N, log):
    seen, frontier = set(), []
    params = parameters(N)
    hosts = set()
    for sums in params:
        host = canon(strip_isolated(masks(N, support(N, sums))))
        hosts.add(host)
        if host not in seen:
            seen.add(host)
            frontier.append(host)
    log(f"N={N}: {len(params)} sum triples up to reflection, {len(hosts)} distinct support "
        f"graphs up to isomorphism")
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


def certify(graphs):
    canon_atom = cache(canon)
    atom_classes = set()
    for g in graphs:
        for a in atoms(g):
            if a & (a - 1):
                atom_classes.add(canon_atom(induced(g, a)))
    stable = sum(verify_graph(a, relaxation_rows(a)) for a in sorted(atom_classes, key=lambda a: (len(a), a)))
    return atom_classes, stable


def part4(N, log):
    graphs = subgraph_closure(N, log)
    atom_classes, stable = certify(graphs)
    by_order = Counter(len(a) for a in atom_classes)
    log(f"N={N}: {len(graphs)} nonempty edge subsets up to isomorphism, {len(atom_classes)} atom "
        f"classes on >=2 vertices, by order {sorted(by_order.items())}")
    log(f"N={N}: exact cube clipping recovered exactly the {stable} stable-set indicators of "
        f"these atom classes; every edge subset is h-perfect")


def part5(Ns, log):
    for N in Ns:
        hosts = {canon(strip_isolated(masks(N, support(N, s)))) for s in parameters(N)}
        atom_classes, stable = certify(hosts)
        log(f"full support graphs on N={N}: {len(hosts)} classes, {len(atom_classes)} atom "
            f"classes, max atom order {max(map(len, atom_classes))}, {stable} stable-set "
            f"indicators recovered; all h-perfect (so is every induced subgraph)")


SUBSET_WINDOWS = (9, 10, 11, 12)
FULL_WINDOWS = (13,)
CYCLE_WINDOWS = (10, 20, 30)


def main():
    """Default: the logged run. With arguments: part 4 (N ...) or 'full N ...' or 'cycles N ...'."""
    def log(s):
        print(s, flush=True)

    args = sys.argv[1:]
    if args:
        what = args[0] if args[0] in ("full", "cycles") else "subsets"
        rest = args[1:] if what != "subsets" else args
        if not rest or not all(a.isdigit() and int(a) >= 3 for a in rest):
            raise SystemExit("usage: three_sums_check.py [full|cycles] N [N ...]  (each N >= 3)")
        Ns = [int(a) for a in rest]
        for N in Ns:
            {"subsets": lambda: part4(N, log), "full": lambda: part5([N], log),
             "cycles": lambda: part3([N], log)}[what]()
        return
    minimal = minimal_graphs()
    log("# Part 1 (probe: the 26 minimal graphs of realize.log under three modes)")
    table = part1(minimal, log)
    log("# Part 2 (sharpness control: a four-sum realization that is not h-perfect)")
    part2(minimal, table, log)
    log("# Part 3 (honeycomb holonomy of every simple cycle of the full support graphs)")
    part3(CYCLE_WINDOWS, log)
    log("# Part 4 (every edge subset)")
    for N in SUBSET_WINDOWS:
        part4(N, log)
    log("# Part 5 (full support graphs, hence all induced subgraphs)")
    part5(FULL_WINDOWS, log)
    log("All checks passed.")


if __name__ == "__main__":
    main()
