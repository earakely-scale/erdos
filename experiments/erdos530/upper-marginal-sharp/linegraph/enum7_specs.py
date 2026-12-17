"""The three 2-connected factor-critical H on 7 vertices with 8 edges (lg_check.py's H7:*:m8 list: C7 plus a chord of
either type, and theta(2,3,3)) and the antihole facet spec of their full odd-set facet x(E(H)) <= 3 on L(H).
Vertex i of L(H) is edge i of H in lg_check.py's edge order. For each H this prints the edge list, the graph6 of
L(H), alpha(L(H)) (= the matching number of H, which must be 3), the order of the automorphism group of L(H) that
antihole/graphs.py uses (unit weights keep all of it) and the spec 'g6:<graph6>:1,...,1:3' for enum_fast/bern_fast.
Usage: python3 -B enum7_specs.py [--spec NAME]   (NAME like H7:C7+1:m8#1; --spec prints only that spec)"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "antihole"))
import lg_check  # noqa: E402
import graphs as AG  # noqa: E402  ../antihole/graphs.py
sys.path.insert(0, os.path.join(HERE, ".."))
from search.graphs import to_graph6  # noqa: E402

if not __debug__:
    raise SystemExit("run without -O: the checks are assert statements")


def specs():
    out = []
    for name, n, E in lg_check.tested_graphs():
        if n != 7 or len(E) != 8:
            continue
        adj = lg_check.line_graph_adj(E)
        code = to_graph6(list(adj))
        spec = "g6:%s:%s:3" % (code, ",".join(["1"] * len(E)))
        m, ladj, indep, alpha, syms = AG.graph(spec)
        assert m == 8 and list(ladj) == list(adj) and alpha == 3, (name, alpha)
        assert lg_check.two_connected(n, E) and lg_check.factor_critical(n, E)
        out.append((name, E, code, alpha, len(syms), spec))
    assert len(out) == 3, out
    return out


if __name__ == "__main__":
    S = specs()
    if len(sys.argv) == 3 and sys.argv[1] == "--spec":
        print(next(s[5] for s in S if s[0] == sys.argv[2]))
        sys.exit(0)
    for name, E, code, alpha, aut, spec in S:
        print("%-20s edges=%s graph6(L(H))=%s alpha=%d |Aut|=%d spec=%s" % (name, E, code, alpha, aut, spec))
