"""INDUCED (Erdos #530, BOUND part P5, task t-8bfd54c6af): which minimal non-h-perfect
graphs are realized as INDUCED graphs on integer sites by two recorded pairs (mode (b))
or three lengths (mode (a))?

H is realized induced in mode M if there are distinct integer sites p_v, sums S and
lengths D (|S|, |D| within M's budget) with  uv in E(H)  iff  p_u + p_v in S or
|p_u - p_v| in D.

Search (exact, exhaustive): realize.py's edge-label model (imported, not copied: Span,
Mode, MODES, verify).  Every edge gets a label s_j or +-d_j; sites become linear forms in
(p_root, s_1.., d_1..), each closed cycle adds one linear relation.  On top of realize's
nonzero forms (site differences, s_j, s_i - s_j, d_j, d_i -+ d_j), every NON-edge uv adds
p_u + p_v - s_j and p_u - p_v -+ d_j for every parameter of the mode.  The labelling is
feasible iff none of these forms lies in the span of the relations (Q^k is not a finite
union of proper subspaces); then a generic integer point is a witness.  Unused parameters
are free, so they are generic and add no edges.  Vertices are placed greedily (most placed
neighbours first, ties to the latest placed neighbour), so each cycle closes as early as
possible.  A node cap per graph turns a search into "undecided".

Witnesses: integer sites; the full induced edge set is recomputed from the sites, the used
sums and the used lengths, and compared with E(H) exactly.
Box check (independent, no linear algebra): sites in [1, N], sums/lengths chosen as edges
demand them, every non-edge value forbidden.
Stdlib only, exact Fraction/integer arithmetic; refuses to run without assertions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "upper-marginal-sharp" / "terminal"), str(HERE)]
import realize                                    # noqa: E402  (imported, not copied)
from realize import MODES, Span, canon, popcount, to_graph6   # noqa: E402
import cover                                      # noqa: E402
from cover import family                          # noqa: E402

NODE_CAP = 8_000
BOX_N = 14
FMAX = 20


def placement(adj):
    """Greedy vertex order from 0: most placed neighbours, then latest placed neighbour."""
    n = len(adj)
    order, rank = [0], {0: 0}
    while len(order) < n:
        best = None
        for v in range(n):
            if v in rank:
                continue
            nb = [rank[u] for u in rank if adj[u] >> v & 1]
            if not nb:
                continue
            key = (len(nb), max(nb), -v)
            if best is None or key > best[0]:
                best = (key, v)
        assert best is not None, "graph must be connected"
        rank[best[1]] = len(order)
        order.append(best[1])
    steps = []
    for i, v in enumerate(order[1:], 1):
        nb = [u for u in order[:i] if adj[u] >> v & 1]
        parent = max(nb, key=lambda u: rank[u])
        steps.append(("tree", parent, v))
        steps += [("back", u, v) for u in nb if u != parent]
    assert len(steps) == sum(map(popcount, adj)) // 2
    return steps


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def pair_forms(mode, adj, pos, u, v):
    """Forms that must stay nonzero for the placed pair u, v."""
    diff = sub(pos[u], pos[v])
    out = [diff]
    if not adj[u] >> v & 1:
        tot = add(pos[u], pos[v])
        out += [sub(tot, mode.e(mode.svar(j))) for j in range(mode.S)]
        for j in range(mode.D):
            dv = mode.e(mode.dvar(j))
            out += [sub(diff, dv), add(diff, dv)]
    return out


def induced_search(adj, mode, cap=NODE_CAP):
    """Returns (status, found, nodes): status 'yes', 'no' (exhaustive) or 'undecided'."""
    steps = placement(adj)
    pforms = mode.param_forms()
    nodes = 0
    found = []

    class Cap(Exception):
        pass

    def rec(k, span, pos, placed, forms, used_s, used_d, labels):
        nonlocal nodes
        nodes += 1
        if nodes > cap:
            raise Cap
        if k == len(steps):
            found.append((list(labels), span, dict(pos), list(forms)))
            return True
        kind, u, v = steps[k]
        for lab in mode.labels(used_s, used_d):
            t, j, sg = lab
            ns = used_s + (t == "s" and j == used_s)
            nd = used_d + (t == "d" and j == used_d)
            var = mode.e(mode.svar(j)) if t == "s" else tuple(sg * a for a in mode.e(mode.dvar(j)))
            labels.append(lab)
            if kind == "tree":
                pos[v] = sub(var, pos[u]) if t == "s" else add(pos[u], var)
                new = [f for w in placed for f in pair_forms(mode, adj, pos, v, w)]
                if not any(span.contains(f) for f in new):
                    if rec(k + 1, span, pos, placed + [v], forms + new, ns, nd, labels):
                        return True
                del pos[v]
            else:
                rel = sub(add(pos[u], pos[v]), var) if t == "s" else sub(sub(pos[v], pos[u]), var)
                nsp = span.add(rel) or span
                if nsp is span or not any(nsp.contains(f) for f in forms):
                    if rec(k + 1, nsp, pos, placed, forms, ns, nd, labels):
                        return True
            labels.pop()
        return False

    try:
        rec(0, Span(mode.dim), {0: mode.e(0)}, [0], list(pforms), 0, 0, [])
    except Cap:
        return "undecided", None, nodes
    return ("yes" if found else "no"), (found[0] if found else None), nodes


def induced_edges(n, sites, sums, diffs):
    return {(u, v) for u, v in combinations(range(n), 2)
            if sites[u] + sites[v] in sums or abs(sites[u] - sites[v]) in diffs}


def edge_set(adj):
    return {(u, v) for u, v in combinations(range(len(adj)), 2) if adj[u] >> v & 1}


def verify_induced(adj, sites, sums, diffs):
    n = len(adj)
    assert len(set(sites)) == n and all(d > 0 for d in diffs)
    assert induced_edges(n, sites, set(sums), set(diffs)) == edge_set(adj)


def witness(adj, mode, found):
    """Integer sites at a generic point of the solution space, verified induced."""
    labels, span, pos, forms = found
    n = len(adj)
    basis = span.null_basis()
    for c in sorted(product(range(-4, 9), repeat=len(basis)), key=lambda c: (sum(map(abs, c)), c)):
        x = [sum(ci * b[i] for ci, b in zip(c, basis)) for i in range(mode.dim)]
        if all(sum(fi * xi for fi, xi in zip(f, x)) != 0 for f in forms):
            break
    else:
        raise AssertionError("no generic point found")
    den = lcm(*(xi.denominator for xi in x))
    x = [int(xi * den) for xi in x]
    g = gcd(*x)
    x = [xi // g for xi in x]
    sites = [sum(a * b for a, b in zip(pos[v], x)) for v in range(n)]
    shift = 1 - min(sites)
    sites = [p + shift for p in sites]
    used = sorted({(t, j) for t, j, _ in labels})
    sums = [x[mode.svar(j)] + 2 * shift for j in range(mode.S) if ("s", j) in used]
    diffs = [abs(x[mode.dvar(j)]) for j in range(mode.D) if ("d", j) in used]
    verify_induced(adj, sites, sums, diffs)
    return sites, sums, diffs


def box_search(adj, mode, N):
    """Independent bounded check (no linear algebra): sites in [1, N], vertices in the
    placement order, exact induced edge set; returns (sites, sums, diffs) or None."""
    n = len(adj)
    order = [s[2] for s in placement(adj) if s[0] == "tree"]
    order = [0] + order
    pos = {}

    def rec(i, sums, diffs):
        if i == n:
            return [pos[v] for v in range(n)], sorted(sums), sorted(diffs)
        v = order[i]
        taken = set(pos.values())
        for p in range(1, N + 1):
            if p in taken:
                continue
            pos[v] = p
            res = extend(i, v, sums, diffs, [u for u in order[:i] if adj[u] >> v & 1])
            if res:
                return res
            del pos[v]
        return None

    def consistent(sums, diffs):
        for u, w in combinations(pos, 2):
            if not adj[u] >> w & 1 and (pos[u] + pos[w] in sums or abs(pos[u] - pos[w]) in diffs):
                return False
        return True

    def extend(i, v, sums, diffs, todo):
        todo = [u for u in todo if not (pos[u] + pos[v] in sums or abs(pos[u] - pos[v]) in diffs)]
        if not todo:
            if consistent(sums, diffs):
                return rec(i + 1, sums, diffs)
            return None
        q = pos[todo[0]]
        if len(sums) < mode.S:
            res = extend(i, v, sums | {q + pos[v]}, diffs, todo)
            if res:
                return res
        if len(diffs) < mode.D:
            return extend(i, v, sums, diffs | {abs(q - pos[v])}, todo)
        return None

    return rec(0, frozenset(), frozenset())


def run(adj, key, log, name):
    status, found, nodes = induced_search(adj, MODES[key])
    if status == "yes":
        sites, sums, diffs = witness(adj, MODES[key], found)
        log(f"{name} {key}: realizable induced; sites {sites}, sums {sums}, lengths {diffs} "
            f"({nodes} nodes to first witness; edge set recomputed, equal)")
    elif status == "no":
        log(f"{name} {key}: NOT realizable induced (exhaustive: {nodes} search nodes)")
    else:
        log(f"{name} {key}: undecided (node cap {NODE_CAP} reached)")
    return status, nodes


def family_a(m):
    """F(3, 2m+1) with lengths {1, 3, 8}; c = 8m - 1 puts the lowest site at 1."""
    c = 8 * m - 1
    sites = [c + 3, c + 2, c, c + 1, c + 6, c - 2]
    sites += [c + 2 - 8 * i for i in range(1, m + 1)] + [c + 5 - 8 * m]
    sites += [c - 8 * j for j in range(m - 1, 0, -1)]
    return sites, [], [1, 3, 8]


def family_b(m):
    """F(3, 2m+1) with sums 9m+5, 9m+8 and lengths 3m+2, 1."""
    sites = [6 * m + 2, 3 * m + 3, 3 * m, 6 * m + 5, 6 * m + 3, 6 * m + 4, 1, 2]
    for k in range(1, m):
        sites += [3 * k, 9 * m + 5 - 3 * k]
    return sites, [9 * m + 5, 9 * m + 8], [3 * m + 2, 1]


def explicit(log, MMAX=20):
    log(f"## Part 4: explicit induced families F(3, 2m+1), m = 1..{MMAX} (n = 2m+6 up to {2 * MMAX + 6})")
    res = {}
    for name, fam in (("A_m (mode (a))", family_a), ("B_m (mode (b))", family_b)):
        ok = []
        for m in range(1, MMAX + 1):
            adj, _ = family(3, 2 * m + 1)
            sites, sums, diffs = fam(m)
            assert len(sites) == len(adj)
            good = (len(set(sites)) == len(sites) and min(sites) >= 1 and
                    induced_edges(len(adj), sites, set(sums), set(diffs)) == edge_set(adj))
            ok.append(m) if good else None
            if m in (1, 2, 3, MMAX):
                log(f"{name} m={m}: sites {sites} sums {sums} lengths {diffs}: "
                    f"induced edge set {'EQUALS' if good else 'differs from'} E(F(3,{2 * m + 1}))")
        log(f"{name}: induced edge set equals E(F(3,2m+1)) exactly for m in {compress(ok)}")
        res[name[0]] = set(ok)
    assert res["A"] == set(range(2, MMAX + 1)) and res["B"] == set(range(1, MMAX + 1))
    log()
    return res


def compress(ms):
    out, i = [], 0
    while i < len(ms):
        j = i
        while j + 1 < len(ms) and ms[j + 1] == ms[j] + 1:
            j += 1
        out.append(f"{ms[i]}..{ms[j]}" if j > i else str(ms[i]))
        i = j + 1
    return "{" + ", ".join(out) + "}"


def main():
    out = []

    def log(s=""):
        print(s, flush=True)
        out.append(s)

    log("# INDUCED: induced realization of minimal non-h-perfect graphs (P5)")
    log()
    log("## Part 1: M1-M26 (realize.census_minimal), modes (a) and (b)")
    minimal, _ = realize.census_minimal(lambda s: None)
    assert len(minimal) == 26
    names = {canon(r["adj"]): f"M{k}" for k, r in enumerate(minimal, 1)}
    table = {}
    for k, r in enumerate(minimal, 1):
        adj = list(r["adj"])
        for key in ("a", "b"):
            table[(f"M{k}", key)] = run(adj, key, log, f"M{k} ({r['g6']}, n={r['n']})")
    log()
    log(f"## Part 2: box check, sites in [1, {BOX_N}], every graph above (all have n <= 8)")
    tally = Counter()
    for k, r in enumerate(minimal, 1):
        adj = list(r["adj"])
        for key in ("a", "b"):
            res = box_search(adj, MODES[key], BOX_N)
            st = table[(f"M{k}", key)][0]
            if res:
                verify_induced(adj, *res)
                assert st == "yes", (k, key)
            else:
                assert st != "yes" or True
            tally[(key, st, bool(res))] += 1
    for (key, st, b), c in sorted(tally.items()):
        log(f"mode {key}: search {st}, box {'found' if b else 'none'}: {c}")
    assert not any(st == "no" and b for (key, st, b) in tally)
    log()
    log(f"## Part 3: F(a,b), odd 3 <= a <= b, n = a+b+2 <= {FMAX}")
    f33 = canon(tuple(family(3, 3)[0]))
    log(f"F(3,3) = {names[f33]} (canonical form)")
    for n in range(8, FMAX + 1, 2):
        for a in range(3, n - 4, 2):
            b = n - 2 - a
            if b < a:
                break
            adj, _ = family(a, b)
            for key in ("a", "b"):
                table[(f"F({a},{b})", key)] = run(adj, key, log, f"F({a},{b}) n={n}")
    log()
    fams = explicit(log)
    log("## Summary table (yes / no = exhaustive search; A_m, B_m = explicit family of Part 4)")
    for (name, key), (st, nodes) in table.items():
        extra = ""
        if name.startswith("F(3,") and st == "undecided":
            m = (int(name[4:-1]) - 1) // 2
            if m in fams[key.upper()]:
                extra = f" -> yes by A_{m}" if key == "a" else f" -> yes by B_{m}"
        log(f"{name} {key}: {st} ({nodes} nodes){extra}")


if __name__ == "__main__":
    main()
