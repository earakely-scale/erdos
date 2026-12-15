#!/usr/bin/env python3
"""Run ../antihole/enum_fast.py or ../antihole/bern_fast.py unchanged on a complete join, by registering the join as
a named graph of a stand-in `graphs` module (every other name is passed through to ../antihole/graphs.py).

  C5K2 = C5 v K2: vertices 0..4 the rim C5 (i ~ i+-1 mod 5), 5 and 6 the K2, every rim-K2 pair an edge.
         Symmetries: dihedral group of the rim x swap(5, 6) (20 elements).
         Inequality for bern_fast (the only non-clique facet, Theorem J): x(rim) + 2 x(5) + 2 x(6) <= 2.

Usage:  python3 join_exact.py enum C5K2 OUT.json [enum_fast options]
        python3 join_exact.py bern C5K2 OUT.json [K]
The enumeration and the Bernstein check are exactly those of ../antihole/NOTES.md §2 (exact certificates; the LP only
steers the search), so their verdicts carry over.  Needs numpy and scipy, as the antihole scripts do."""
import os, runpy, sys, types

HERE = os.path.dirname(os.path.abspath(__file__))
AH = os.path.normpath(os.path.join(HERE, '..', 'antihole'))
sys.path.insert(0, AH)
import graphs as AG  # noqa: E402  ../antihole/graphs.py
sys.path.insert(0, HERE)
from join_check import join_graph, side_graph  # noqa: E402


def graph(name):
    if name != 'C5K2': return AG.graph(name)
    n1, adj1, _, _ = side_graph('C5'); n2, adj2, _, _ = side_graph('K2')
    n, adj, indep = join_graph(n1, adj1, n2, adj2)
    alpha = max(bin(S).count('1') for S in indep)
    syms = []
    for r in range(5):
        for sw in (False, True):
            for refl in (False, True):
                rim = [((r - v) if refl else (v + r)) % 5 for v in range(5)]
                syms.append(rim + ([6, 5] if sw else [5, 6]))
    for p in syms:
        assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
    return n, adj, indep, alpha, syms


def extra_ineqs(name):
    if name != 'C5K2': return AG.extra_ineqs(name)
    return [([1, 1, 1, 1, 1, 2, 2], 2)]


def main():
    if not __debug__: raise SystemExit('run with assertions enabled (no -O)')
    if len(sys.argv) < 4 or sys.argv[1] not in ('enum', 'bern'):
        raise SystemExit(__doc__)
    mod = types.ModuleType('graphs'); mod.graph = graph; mod.extra_ineqs = extra_ineqs
    sys.modules['graphs'] = mod
    script = os.path.join(AH, 'enum_fast.py' if sys.argv[1] == 'enum' else 'bern_fast.py')
    sys.argv = [script] + sys.argv[2:]
    runpy.run_path(script, run_name='__main__')


if __name__ == '__main__':
    main()
