"""../antihole/enum_fast.py, unchanged, plus one fallback for a HiGHS presolve error (ENUM7.md, t-9215289d12).
On H7:theta(2,3,3):m8#1, job 61 reaches a node whose 24 rows d.a >= 1 (a >= 1) are feasible: a = (9,8,6,2,3,5,6,4)
satisfies them exactly. HiGHS with presolve reports the system infeasible, and the Farkas LP is infeasible too,
so enum_fast.py stops with 'no Farkas certificate found'. The fallback acts only then. It solves the same LP
with presolve off and keeps the point only if the exact integer check of enum_fast.lp_point passes. Otherwise it
stops as before. Everywhere else enum_fast.py's own code runs, so a run that enum_fast.py finishes gives the same
job files. A branch is still pruned only with an exactly checked certificate.
Same arguments as ../antihole/enum_fast.py; each fallback prints one line to stderr."""
import os, sys, importlib.util
import numpy as np
from scipy.optimize import linprog

src = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'antihole', 'enum_fast.py')
spec = importlib.util.spec_from_file_location('enum_fast', src)
E = importlib.util.module_from_spec(spec)
sys.modules['enum_fast'] = E          # the worker pool pickles E.run_job by module name
spec.loader.exec_module(E)            # parses sys.argv like enum_fast.py; main() is not run on import

_lp_point = E.lp_point

def lp_point(rows):
    try:
        return _lp_point(rows)
    except AssertionError as e:
        if str(e) != 'no Farkas certificate found': raise
    n = E.n
    r = linprog(np.zeros(n), A_ub=-np.array(rows, dtype=float), b_ub=-np.ones(len(rows)), bounds=[(1, None)] * n,
                method='highs', options={'presolve': False})
    assert r.status == 0, 'no Farkas certificate found, and no LP point with presolve off'
    a = np.rint(r.x * 1000).astype(np.int64)
    assert all(int(x) >= 1 for x in a) and all(sum(d[u] * int(a[u]) for u in range(n)) >= 1 for d in rows), "LP point fails exactly"
    E.stats['lp_feasible'] += 1
    print('presolve-off fallback: %d rows, exact integer point %s' % (len(rows), [int(x) for x in a]), file=sys.stderr, flush=True)
    return a

E.lp_point = lp_point

if __name__ == '__main__':
    E.main()
