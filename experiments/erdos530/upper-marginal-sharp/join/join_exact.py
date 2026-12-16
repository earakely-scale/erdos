#!/usr/bin/env python3
"""Run ../antihole/enum_fast.py, ../antihole/bern_fast.py or ../antihole/stab_check.py unchanged on a complete join,
by registering the join as a named graph of a stand-in `graphs` module (every other name is passed through to
../antihole/graphs.py).

  C5K2 = C5 v K2: vertices 0..4 the rim C5 (i ~ i+-1 mod 5), 5 and 6 the K2, every rim-K2 pair an edge.
         Symmetries: dihedral group of the rim x swap(5, 6) (20 elements).
         Inequality for bern_fast (the only non-clique facet, Theorem J): x(rim) + 2 x(5) + 2 x(6) <= 2.
  C5K3 = C5 v K3: vertices 0..4 the rim C5, 5, 6 and 7 the triangle K3, every rim-triangle pair an edge.
         Symmetries: dihedral group of the rim x S3 on {5, 6, 7} (60 elements).
         Inequality for bern_fast (the only non-clique facet, Theorem J): x(rim) + 2 (x(5) + x(6) + x(7)) <= 2.
  C5K4 = C5 v K4: vertices 0..4 the rim C5, 5..8 the clique. The 240 symmetries preserve the join facet
         x(rim) + 2 x(K4) <= 2.
  A7K1 = complement of C7, v K1: vertices 0..6 the antihole (i ~ j iff |i - j| mod 7 not in {1, 6}), 7 the hub,
         every antihole-hub pair an edge.  Symmetries: dihedral group of the antihole, hub fixed (14 elements).
         extra_ineqs (for stab_check, as for the wheels W<n>): the antihole rank x(0..6) <= 2 and, last (the one
         bern_fast checks; the only non-clique facet, Theorem J), the join facet x(0..6) + 2 x(7) <= 2.
  A7K2 = complement of C7, v K2: adjacent hubs 7 and 8. Its 28 symmetries also permit swapping the hubs.
         The join facet is x(0..6) + 2 (x(7) + x(8)) <= 2.

Usage:  python3 join_exact.py enum C5K2|C5K3|C5K4|A7K1|A7K2 OUT.json [enum_fast options]
        python3 join_exact.py merge C5K2|C5K3|A7K1 OUT.json --jobs DIR [--workers 4]   (merge_par.py: enum_fast's final phase in parallel)
        python3 join_exact.py bern C5K2|C5K3|C5K4|A7K1|A7K2 OUT.json [K]
        python3 join_exact.py stab C5K4|A7K1|A7K2     (../antihole/stab_check.py, unchanged)
The enumeration and the Bernstein check are exactly those of ../antihole/NOTES.md §2 (exact certificates; the LP only
steers the search), so their verdicts carry over.  Needs numpy and scipy, as the antihole scripts do."""
import itertools, math, os, runpy, sys, types

HERE = os.path.dirname(os.path.abspath(__file__))
AH = os.path.normpath(os.path.join(HERE, '..', 'antihole'))
sys.path.insert(0, AH)
import graphs as AG  # noqa: E402  ../antihole/graphs.py
sys.path.insert(0, HERE)
from join_check import join_graph, side_graph  # noqa: E402


JOINS = {'C5K2': 2, 'C5K3': 3, 'C5K4': 4}   # C5 v K<m>: the size m of the clique side


def graph(name):
    if name == 'A7K1': return graph_A7K1()
    if name == 'A7K2': return graph_antihole_clique(2)
    if name not in JOINS: return AG.graph(name)
    m = JOINS[name]
    n1, adj1, _, _ = side_graph('C5'); n2, adj2, _, _ = side_graph('K%d' % m)
    n, adj, indep = join_graph(n1, adj1, n2, adj2)
    alpha = max(bin(S).count('1') for S in indep)
    syms = []
    for r in range(5):
        for sw in itertools.permutations(range(5, 5 + m)):
            for refl in (False, True):
                rim = [((r - v) if refl else (v + r)) % 5 for v in range(5)]
                syms.append(rim + list(sw))
    assert len(syms) == len(set(map(tuple, syms))) == 10 * math.factorial(m)
    for p in syms:
        assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
    return n, adj, indep, alpha, syms


def graph_A7K1():
    return graph_antihole_clique(1)


def graph_antihole_clique(m):
    n1, adj1, _, _ = side_graph('A7'); n2, adj2, _, _ = side_graph('K%d' % m)
    n, adj, indep = join_graph(n1, adj1, n2, adj2)
    alpha = max(bin(S).count('1') for S in indep)
    assert n == 7 + m
    assert all((adj[i] >> j & 1) == (i != j and (i >= 7 or j >= 7 or (i - j) % 7 not in (1, 6)))
               for i in range(n) for j in range(n))
    assert len(indep) == 15 + m and alpha == 2
    syms = [[((r - v) if refl else (v + r)) % 7 for v in range(7)] + list(hubs)
            for r in range(7) for refl in (False, True) for hubs in itertools.permutations(range(7, n))]
    assert len(syms) == len(set(map(tuple, syms))) == 14 * math.factorial(m)
    for p in syms:
        assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
    return n, adj, indep, alpha, syms


def extra_ineqs(name):
    if name == 'A7K1': return [([1] * 7 + [0], 2), ([1] * 7 + [2], 2)]
    if name == 'A7K2': return [([1] * 7 + [0, 0], 2), ([1] * 7 + [2, 2], 2)]
    if name not in JOINS: return AG.extra_ineqs(name)
    return [([1] * 5 + [2] * JOINS[name], 2)]


def install_lp_guard(report_every=60):
    """HiGHS presolve can report a feasible system as infeasible: on C5K3 (job 939) {d.a >= 1, a >= 1} with 39 rows was
    declared infeasible, while presolve off returns a = (3, 2, 5, 10, 6, 7, 4, 9), which satisfies every row exactly.
    enum_fast.py then finds no Farkas certificate and stops (its asserts never let an LP verdict prune without an exact
    certificate). This guard retries any non-optimal linprog call once with presolve off and keeps the retry only if it
    is optimal (a rescue). It changes no verdict rule: an LP point is still checked exactly in integers, and a prune
    still needs an exact Farkas certificate. A truly infeasible system stays infeasible, so earlier runs are unaffected.
    Retries and rescues are counted in shared counters (fork workers inherit them); each rescue is printed to stderr
    when it happens, and the totals every report_every seconds (0: never) and at the end of `enum`."""
    import multiprocessing as mp, threading, time
    import scipy.optimize as so
    if getattr(so.linprog, 'guarded', False): return so.linprog
    plain = so.linprog
    ctx = mp.get_context('fork')
    retries, rescues = ctx.Value('q', 0), ctx.Value('q', 0)

    def linprog(*a, **kw):
        r = plain(*a, **kw)
        if r.status != 0:
            opts = dict(kw.get('options') or {}); opts['presolve'] = False
            r2 = plain(*a, **dict(kw, options=opts))
            with retries.get_lock(): retries.value += 1
            if r2.status == 0:
                with rescues.get_lock(): rescues.value += 1
                print('LP guard: rescue (HiGHS status %d with presolve, optimal without): %d rescues, %d retries so far'
                      % (r.status, rescues.value, retries.value), file=sys.stderr, flush=True)
                return r2
        return r
    linprog.guarded = True; linprog.retries = retries; linprog.rescues = rescues
    so.linprog = linprog
    if report_every:
        def report():
            while True:
                time.sleep(report_every)
                print(guard_totals(linprog), file=sys.stderr, flush=True)
        threading.Thread(target=report, daemon=True).start()
    return linprog


def guard_totals(lp):
    return 'LP guard totals: %d non-optimal HiGHS calls retried with presolve off, %d rescues' % (lp.retries.value, lp.rescues.value)


def main():
    if not __debug__: raise SystemExit('run with assertions enabled (no -O)')
    if len(sys.argv) < 3 or sys.argv[1] not in ('enum', 'merge', 'bern', 'stab') or (sys.argv[1] != 'stab' and len(sys.argv) < 4):
        raise SystemExit(__doc__)
    mod = types.ModuleType('graphs'); mod.graph = graph; mod.extra_ineqs = extra_ineqs
    sys.modules['graphs'] = mod
    guard = install_lp_guard() if sys.argv[1] == 'enum' else None
    script = {'enum': os.path.join(AH, 'enum_fast.py'), 'merge': os.path.join(HERE, 'merge_par.py'),
              'bern': os.path.join(AH, 'bern_fast.py'), 'stab': os.path.join(AH, 'stab_check.py')}[sys.argv[1]]
    sys.argv = [script] + sys.argv[2:]
    runpy.run_path(script, run_name='__main__')
    if guard is not None: print(guard_totals(guard), flush=True)


if __name__ == '__main__':
    main()
