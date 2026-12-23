"""SIGFOLD3 (Erdos #530, BOUND P8j, t-0cc24cd6cd): a terminal host with mu = 2.

SIGFOLD2 section 4 asks for a terminal host in which atoms of distinct signatures share a
vertex (mu >= 2).  DENSITY's "any fixed connected graph" layout, applied to the graph
G = W5 v W5 (two five-wheels glued at one rim vertex, 11 vertices, 20 edges), gives one:
the unchanged refiner (reach_fastrefine.refine, ordinary table; DENSITY covers the final table on paper) returns t = k*T
isolated copies of G, each copy has exactly two clique-cutset atoms (the two wheels), they
share the glue vertex, and their signatures are disjoint sets of translations.  So
mu = 2 and there are t = Theta(m^{3/4}) shared vertices.

For every row this script asserts: the refinement output is exactly the copies (terminal,
every edge carries its own rule-4 Yes witness), max degree 6 < L, the (T0)-(T2) and
rule-5 bounds that density.replay asserts, census.atoms splits each copy into the two
wheels, both are W5 (SIGFOLD.is_w5), their signatures differ and they meet in exactly the
glue vertex; then it runs SIGFOLD2.analyse (exact MILP nu, tau, nu_sigma; signature cover
with all SIGFOLD assertions) and asserts N = 2k, mu = 2, nu = tau = t, sum nu_sigma = 2t.
Imports sigfold.py, sigfold2.py, density.py, reach_fastrefine.py, census.py unchanged.
Deterministic log on stdout; timing on stderr; refuses to run without assertions.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run with assertions enabled")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import sigfold2                                        # noqa: E402  (sets sys.path)
from sigfold import (census, make_host, refine, thresholds, witness_from_pair,  # noqa: E402
                     A_edges, is_w5)

# wheel A: rim 0-1-2-3-4, hub 5;  wheel B: rim 0-6-7-8-9, hub 10;  glue vertex 0
RIM_A, HUB_A = [0, 1, 2, 3, 4], 5
RIM_B, HUB_B = [0, 6, 7, 8, 9], 10
GLUED_EDGES = ([(RIM_A[i], RIM_A[(i + 1) % 5]) for i in range(5)] + [(v, HUB_A) for v in RIM_A]
               + [(RIM_B[i], RIM_B[(i + 1) % 5]) for i in range(5)] + [(v, HUB_B) for v in RIM_B])
ORDER = 11
assert len(set(map(frozenset, GLUED_EDGES))) == 20


def row(log, level, table, pools):
    degree_cutoff, _, _, cutoff, vertex_cutoff = thresholds(level, table)
    copies = cutoff
    host, target, marks, helpers, rows = make_host(pools, copies, False, ORDER, GLUED_EDGES)
    live, adj, record, edges, origin, steps, _ = refine(host, target, level, table=table)
    live = set(live)

    # terminal output = the copies, every edge witnessed by its own recorded pair (DENSITY)
    assert record == [v for pair in marks for v in pair]
    assert steps == len(marks) + 1 and live == {v for r in rows for v in r}
    assert {frozenset(c) for c in census.components(live, adj)} == set(map(frozenset, rows))
    lengths = {b - a: (a, b) for a, b in marks}
    assert len(lengths) == len(marks)
    for e in edges:
        a, b = sorted(e)
        assert origin[e] == ("4yes", lengths[b - a])
    degrees = Counter(v for e in GLUED_EDGES for v in e)
    m = level ** 8
    assert 1 <= min(host) and max(host) <= m * m
    assert len(live) <= len(host) <= 24 * m and len(record) * level <= 12 * len(host)
    assert max(len(adj[v]) for v in live) == max(degrees.values()) == 6 < degree_cutoff
    nonedges = Counter()
    for r in rows:
        nonedges.update(b - a for a, b in combinations(r, 2) if b not in adj[a])
    edge_free = sum(n * (n - 1) // 2 for n in nonedges.values())
    assert edge_free <= 24 * m * level ** 3
    assert (ORDER - 1 - min(degrees.values())) * (copies - 1) < vertex_cutoff

    edge_wit = {}
    for v in live:
        for u in adj[v]:
            if u > v:
                e = frozenset((u, v))
                edge_wit[e] = witness_from_pair(u, v, origin[e][1])
    atoms = []
    for r in rows:
        assert {frozenset((r[i], r[j])) for i, j in GLUED_EDGES} == \
            {frozenset((a, b)) for a in r for b in adj[a]}
        wa = sorted(r[i] for i in RIM_A + [HUB_A])
        wb = sorted(r[i] for i in RIM_B + [HUB_B])
        got = sorted(sorted(A) for A in census.atoms(r, adj))
        assert got == sorted([wa, wb]), got
        assert is_w5(wa, adj) and is_w5(wb, adj)
        assert set(wa) & set(wb) == {r[0]}
        sa = frozenset(edge_wit[e] for e in A_edges(wa, edge_wit))
        sb = frozenset(edge_wit[e] for e in A_edges(wb, edge_wit))
        assert len(sa) == len(sb) == 10 and not sa & sb
        atoms += [tuple(wa), tuple(wb)]
    t = len(rows)
    name = f"G=W5vW5 L={level} {table}, {pools} pool{'s' if pools > 1 else ''}"
    N, mu = sigfold2.analyse(log, name, live, atoms, edge_wit, max(len(adj[v]) for v in live))
    assert N == 2 * pools and mu == 2
    return t


def main():
    def log(s=""):
        print(s, flush=True)

    log("# SIGFOLD3 (t-0cc24cd6cd): DENSITY layout of two five-wheels glued at a rim vertex")
    log()
    log("Columns as in sigfold2.log: live sites, max degree, atoms, max atom size a, signatures N,")
    log("local multiplicity mu, nu, tau (exact MILP), sum_sigma nu_sigma, w*, sum w_s nu_s,")
    log("w*(1+a(mu-1))nu, N w* nu.")
    log()
    log("| row | U | Delta | atoms | a | N | mu | nu | tau | sum nu_s | w* | sum w_s nu_s "
        "| w*(1+a(mu-1))nu | N w* nu |")
    log("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    for level, table, pools in ((7, "ordinary", 1), (7, "ordinary", 2), (8, "ordinary", 1),
                                (8, "ordinary", 2)):
        row(log, level, table, pools)
    log()
    log("Asserted on every row: output = the k*T copies (terminal, rule-4 Yes witness per edge),")
    log("max degree 6 < L, (T0)-(T2) and rule-5 bounds as in density.replay; each copy has exactly")
    log("two atoms (census.atoms), both W5, with disjoint 10-element signatures, meeting in one")
    log("vertex; N = 2k, mu = 2; SIGFOLD2 chain tau <= |cover| <= sum w_s nu_s <= w* sum nu_s and")
    log("nu <= sum nu_s <= (1 + a(mu-1)) nu.")


if __name__ == "__main__":
    t0 = time.time()
    main()
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)
