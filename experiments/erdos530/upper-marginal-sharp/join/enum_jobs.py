#!/usr/bin/env python3
"""Run ../antihole/enum_fast.py's own run_job (its code unchanged, loaded with join_exact.py's stand-in graphs) on single
jobs of a join, one by one, so that one failing job doesn't stop the rest. With LP_GUARD=1 in the environment,
join_exact.install_lp_guard() is installed first (as `join_exact.py enum` does). On a failing LP call the rows and
the HiGHS statuses are dumped to FAIL_<job>.json in the current directory.
Used for §5c: rerun of job 939 under the guard, and the guard invariance check (logs/enum_C5K3_guardcheck.log):
  mkdir /tmp/gc && cp JOBDIR/frontier.json /tmp/gc/ && LP_GUARD=1 python3 -B enum_jobs.py C5K3 /tmp/gc 1 49 74 ...
then compare /tmp/gc/job_*.json with JOBDIR's (leaves and stats).
Usage: python3 enum_jobs.py NAME JOBDIR WORKERS [job ids...]   (no ids: every job not yet done)
Exit status 0 if every job ran, 1 if any job failed (the failing ids are listed at the end; the other jobs still run).
Compare a rerun dir with the original jobs dir with cmp_jobs.py (leaves and stats per job)."""
import sys, os, json, runpy, types, traceback, time
from multiprocessing import get_context
if not __debug__: raise RuntimeError('run with assertions enabled')
JOIN = os.path.dirname(os.path.abspath(__file__))
HERE = os.getcwd()
sys.path.insert(0, JOIN)
import join_exact as JE  # noqa: E402
mod = types.ModuleType('graphs'); mod.graph = JE.graph; mod.extra_ineqs = JE.extra_ineqs
sys.modules['graphs'] = mod
GUARD = JE.install_lp_guard(report_every=0) if os.environ.get('LP_GUARD') == '1' else None
if len(sys.argv) < 4: raise SystemExit(__doc__)
name = sys.argv[1]; jobdir = sys.argv[2]; workers = int(sys.argv[3]); only = [int(x) for x in sys.argv[4:]]
sys.argv = ['enum_fast.py', name, os.devnull, '--jobs', jobdir, '--workers', '1']
g = runpy.run_path(os.path.join(JE.AH, 'enum_fast.py'), run_name='enum_fast_mod')
G = g['run_job'].__globals__
import numpy as np  # noqa: E402
from scipy.optimize import linprog  # noqa: E402
orig_lp = G['lp_point']
CUR = {}

def lp_dbg(rows):
    try:
        return orig_lp(rows)
    except AssertionError:
        n = G['n']
        A = -np.array(rows, dtype=float); b = -np.ones(len(rows))
        r1 = linprog(np.zeros(n), A_ub=A, b_ub=b, bounds=[(1, None)] * n, method='highs')
        R = -np.array(rows, dtype=float); m = len(rows)
        r2 = linprog(np.zeros(m), A_ub=-R.T, b_ub=np.zeros(n), A_eq=np.ones((1, m)), b_eq=[1],
                     bounds=[(0, None)] * m, method='highs-ds')
        json.dump(dict(job=CUR.get('k'), rows=[list(map(int, d)) for d in rows], lp_status=int(r1.status),
                       lp_msg=r1.message, farkas_status=int(r2.status), farkas_msg=r2.message),
                  open(os.path.join(HERE, 'FAIL_%s.json' % CUR.get('k')), 'w'))
        raise
G['lp_point'] = lp_dbg

def one(j):
    CUR['k'] = j[0]
    t0 = time.time()
    try:
        k, st = g['run_job'](j)
        return j[0], st, round(time.time() - t0, 1), ''
    except Exception as e:
        return j[0], 'FAILED', round(time.time() - t0, 1), repr(e)

if __name__ == '__main__':
    front = json.load(open(os.path.join(jobdir, 'frontier.json')))
    jobs = [(k, ch, w) for k, (ch, w) in enumerate(front)]
    todo = [j for j in jobs if (not only or j[0] in only) and not os.path.exists(os.path.join(jobdir, 'job_%05d.json' % j[0]))]
    print('todo', len(todo), flush=True)
    failed = []
    with get_context('fork').Pool(workers) as pool:
        for k, st, sec, err in pool.imap_unordered(one, todo, chunksize=1):
            if st != 'done': failed.append(k)
            if st != 'done' or k % 25 == 0:
                print(k, st, sec, err, time.strftime('%H:%M:%S'), flush=True)
    print('end', time.strftime('%H:%M:%S'), flush=True)
    if GUARD is not None: print(JE.guard_totals(GUARD), flush=True)
    # a failing job writes no job file; the other jobs still run, and the exit status says whether any failed
    if failed:
        print('FAILED jobs (no job file written):', len(failed), sorted(failed), flush=True)
        sys.exit(1)
    print('all', len(todo), 'jobs done', flush=True)
