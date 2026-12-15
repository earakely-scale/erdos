"""Fast, resumable, exact enumeration of all generic maximum-a-weight rules (a > 0) on a named graph of graphs.py.
Same output and the same DFS as enum_rules_g.py (t-656776cb65): the branching subsets X (more than one maximal
independent subset) in order of size; at X choose the argmax S and keep the rows w_a(S) - w_a(T) >= 1 for every
other maximal T of X, with a >= 1. What changes is how each child of a DFS node is decided:
  1. Sample points. A fixed set of random integer vectors a >= 1 is carried down the tree: a node keeps the points
     that realise all its choices strictly. A child that keeps a point is feasible, and that integer point is its
     witness (integer weights give margin >= 1 automatically). No LP.
  2. Exact cheap certificates. A child with no point is first tested for a 2-row Farkas certificate: a new row d
     and a row e already on the path with d + e <= 0 componentwise. (By Lemma M of NOTES.md, a choice at X is
     mostly forced by the pairs S, T with S u T smaller than X, and then this certificate exists.) Then 3 rows.
  3. LP (HiGHS) as in enum_rules_g.py: infeasible -> a rational Farkas certificate checked exactly; feasible -> the
     LP point is scaled by 1000 and rounded to integers, checked exactly, and carried down as a new point.
Every leaf is re-checked at the end in exact integer arithmetic against all its choices, and every pruned branch
has an exact certificate (types 2, 3 or LP-Farkas), so the enumeration is complete and exact.
Resumable: the tree is cut at depth --split; each subtree is a job whose leaves go to <jobs>/job_<k>.json (written
atomically). A rerun skips finished jobs. --workers runs jobs in parallel processes.
For n <= 7, --cones selects the exact ray enumeration in ../exact7/cones.py.
Usage: python3 enum_fast.py A7 logs/rules_A7.json [--workers 3] [--split 14] [--jobs jobs/A7] [--samples 60000]"""
import sys, os, json, time, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from graphs import graph
if not __debug__: raise RuntimeError("run with assertions enabled")
ap = argparse.ArgumentParser()
ap.add_argument('name'); ap.add_argument('out')
ap.add_argument('--cones', action='store_true', help='use exact cone cuts for n <= 7 (exact7/NOTES.md)')
ap.add_argument('--workers', type=int, default=1)
ap.add_argument('--split', type=int, default=None, help='job depth (number of branching subsets fixed per job)')
ap.add_argument('--jobs', default=None, help='job directory (default jobs/<name> beside this script)')
ap.add_argument('--samples', type=int, default=60000)
ap.add_argument('--seed', type=int, default=1)
args = ap.parse_args()
name = args.name
graph_data = graph(name)
n, adj, I, _, syms = graph_data
if args.cones and __name__ == '__main__':
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    from exact7.cones import enumerate_rules
    enumerate_rules(name, graph_data, args.out)
    sys.exit(0)

import numpy as np
from scipy.optimize import linprog

def maximal_in(X):
    c = [S for S in I if not S & ~X]
    return [S for S in c if not any(T != S and (T & S) == S for T in c)]
order = sorted(range(1 << n), key=lambda X: (bin(X).count('1'), X))
MX = {X: maximal_in(X) for X in order}
branch = [X for X in order if len(MX[X]) > 1]
B = len(branch)
split = args.split if args.split is not None else min(B, 2 * n)
if not 0 <= split <= B: ap.error('--split must be between 0 and %d' % B)
if args.samples < 0 or args.workers < 1: ap.error('--samples >= 0 and --workers >= 1')
jobdir = args.jobs or os.path.join(os.path.dirname(os.path.abspath(__file__)), 'jobs', name)   # git-ignored
vec = lambda S: [(S >> u) & 1 for u in range(n)]
MAT = [np.array([vec(S) for S in MX[X]], dtype=np.int64) for X in branch]
# new rows of choice c at level i: d = vec(S) - vec(T) for T != S, meaning d.a >= 1
NEW = [[[tuple(vec(S)[u] - vec(T)[u] for u in range(n)) for T in MX[X] if T != S] for S in MX[X]] for X in branch]

def samples():
    rng = np.random.default_rng(args.seed)
    m = args.samples // 3
    parts = [rng.integers(1, 1 << 20, size=(m, n)),
             np.floor(rng.exponential(size=(m, n)) * (1 << 16)) + 1,
             np.floor(np.exp(rng.normal(size=(args.samples - 2 * m, n)) * 2) * (1 << 12)) + 1]
    P = np.concatenate(parts).astype(np.int64)
    assert (P >= 1).all() and (P < (1 << 40)).all()
    return P

stats = dict(nodes=0, sample=0, cert2=0, cert3=0, lp_feasible=0, lp_farkas=0)

def farkas(rows):
    """{d.a >= 1 for d in rows, a >= 1} infeasible iff some y >= 0, y != 0 has sum y_i d_i <= 0 componentwise.
    Find y by LP, rationalize, and check it exactly (as enum_rules_g.py)."""
    R = -np.array(rows, dtype=float); m = len(rows)
    res = linprog(np.zeros(m), A_ub=-R.T, b_ub=np.zeros(n), A_eq=np.ones((1, m)), b_eq=[1], bounds=[(0, None)] * m, method='highs-ds')
    assert res.status == 0, "no Farkas certificate found"
    supp = [i for i in range(m) if res.x[i] > 1e-12]
    y = {i: Fr(float(res.x[i])).limit_denominator(10 ** 6) for i in supp}
    assert y and all(v > 0 for v in y.values())
    assert all(sum(y[i] * rows[i][u] for i in supp) <= 0 for u in range(n)), "Farkas certificate fails exactly"

def lp_point(rows):
    A = -np.array(rows, dtype=float); b = -np.ones(len(rows))
    r = linprog(np.zeros(n), A_ub=A, b_ub=b, bounds=[(1, None)] * n, method='highs')
    if r.status != 0:
        farkas(rows); stats['lp_farkas'] += 1
        return None
    a = np.rint(r.x * 1000).astype(np.int64)
    assert all(int(x) >= 1 for x in a) and all(sum(d[u] * int(a[u]) for u in range(n)) >= 1 for d in rows), "LP point fails exactly"
    stats['lp_feasible'] += 1
    return a

def cheap_cert(rows, rowset, new):
    """Exact Farkas certificates with 0/1 multipliers on 2 or 3 rows, each containing a new row."""
    for d in new:
        neg = tuple(-x for x in d)
        if neg in rowset: stats['cert2'] += 1; return True
    E = np.array(rows, dtype=np.int64).reshape(len(rows), n)
    for d in new:
        D = np.array(d, dtype=np.int64)
        F = E + D
        if (F <= 0).all(1).any():
            j = int(np.nonzero((F <= 0).all(1))[0][0])
            assert all(d[u] + rows[j][u] <= 0 for u in range(n)); stats['cert2'] += 1; return True
        for d2 in new:          # two new rows
            if d2 is not d and all(d[u] + d2[u] <= 0 for u in range(n)): stats['cert2'] += 1; return True
    for d in new:
        F = E + np.array(d, dtype=np.int64)             # need e with e <= -F_i
        G = (E[None, :, :] <= -F[:, None, :]).all(2)
        if G.any():
            i, j = map(int, np.argwhere(G)[0])
            assert all(d[u] + rows[i][u] + rows[j][u] <= 0 for u in range(n)); stats['cert3'] += 1; return True
    return False

def descend(i, rows, rowset, pts, choice, leaves, stop):
    """DFS from level i with the path's rows, the points realising them, and the choices so far."""
    stats['nodes'] += 1
    if i == stop:
        # With --split 0 and no samples, unit weights witness the empty prefix.
        point = [1] * n if i == 0 and not len(pts) else pts[0]
        leaves.append((list(choice), [int(x) for x in point]))
        return
    W = pts @ MAT[i].T
    top = W.max(1)
    generic = (W == top[:, None]).sum(1) == 1
    best = np.where(generic, W.argmax(1), -1)
    for c in range(len(MX[branch[i]])):
        new = NEW[i][c]
        grp = pts[best == c]
        if len(grp):
            stats['sample'] += 1
        elif cheap_cert(rows, rowset, new):
            continue
        else:
            a = lp_point(rows + new)
            if a is None: continue
            grp = a[None, :]
        add = [d for d in new if d not in rowset]
        choice.append(c)
        descend(i + 1, rows + add, rowset | set(add), grp, choice, leaves, stop)
        choice.pop()

def replay(prefix, P):
    """Rows, row set and points of the node reached by the choices in prefix (and an LP point if no sample)."""
    rows, rowset = [], set()
    for i, c in enumerate(prefix):
        for d in NEW[i][c]:
            if d not in rowset: rows.append(d); rowset.add(d)
    pts = P
    for i, c in enumerate(prefix):
        W = pts @ MAT[i].T; top = W.max(1)
        ok = ((W == top[:, None]).sum(1) == 1) & (W.argmax(1) == c)
        pts = pts[ok]
    return rows, rowset, pts

def run_job(arg):
    k, prefix, witness = arg
    path = os.path.join(jobdir, 'job_%05d.json' % k)
    if os.path.exists(path): return k, 'skipped'
    for key in stats: stats[key] = 0
    t0 = time.time()
    P = samples()
    rows, rowset, pts = replay(prefix, P)
    if not len(pts): pts = np.array([witness], dtype=np.int64)
    leaves = []
    descend(len(prefix), rows, rowset, pts, list(prefix), leaves, B)
    tmp = path + '.tmp'
    json.dump(dict(job=k, prefix=prefix, leaves=leaves, stats=dict(stats), seconds=round(time.time() - t0, 1)), open(tmp, 'w'))
    os.replace(tmp, path)
    return k, 'done'

def main():
    t0 = time.time()
    os.makedirs(jobdir, exist_ok=True)
    P = samples()
    print(name, 'branching X', B, 'split depth', split, 'samples', len(P), 'jobs dir', jobdir, flush=True)
    front = []
    descend(0, [], set(), P, [], front, split)
    jobs = [(k, ch, w) for k, (ch, w) in enumerate(front)]
    meta = os.path.join(jobdir, 'frontier.json')
    if os.path.exists(meta):
        assert json.load(open(meta)) == [[ch, w] for _, ch, w in jobs], 'frontier changed: use a fresh --jobs dir'
    else:
        json.dump([[ch, w] for _, ch, w in jobs], open(meta, 'w'))
    print('frontier nodes (jobs)', len(jobs), 'frontier stats', stats, round(time.time() - t0), 's', flush=True)
    todo = [j for j in jobs if not os.path.exists(os.path.join(jobdir, 'job_%05d.json' % j[0]))]
    print('jobs to run', len(todo), 'already done', len(jobs) - len(todo), flush=True)
    if todo:
        if args.workers > 1:
            import multiprocessing as mp
            with mp.get_context('fork').Pool(args.workers) as pool:
                for cnt, (k, st) in enumerate(pool.imap_unordered(run_job, todo, chunksize=1)):
                    if cnt % max(1, len(todo) // 20) == 0: print('job', k, st, cnt + 1, '/', len(todo), round(time.time() - t0), 's', flush=True)
        else:
            for cnt, j in enumerate(todo):
                k, st = run_job(j)
                if cnt % max(1, len(todo) // 20) == 0: print('job', k, st, cnt + 1, '/', len(todo), round(time.time() - t0), 's', flush=True)
    # ---- merge, exact re-check of every leaf, symmetry classes ----
    tot = dict.fromkeys(stats, 0); rules = set(); nleaves = 0
    for k, ch, w in jobs:
        J = json.load(open(os.path.join(jobdir, 'job_%05d.json' % k)))
        assert J['job'] == k and J['prefix'] == ch
        for key in tot: tot[key] += J['stats'][key]
        for choice, a in J['leaves']:
            assert len(choice) == B and choice[:len(ch)] == ch and all(x >= 1 for x in a)
            for i, X in enumerate(branch):         # exact: the integer point realises every choice strictly
                M = MX[X]; wS = sum(a[u] for u in range(n) if M[choice[i]] >> u & 1)
                assert all(wS > sum(a[u] for u in range(n) if T >> u & 1) for T in M if T != M[choice[i]])
            f = {X: MX[X][choice[i]] for i, X in enumerate(branch)}
            rules.add(tuple(f.get(X, MX[X][0]) for X in range(1 << n)))
            nleaves += 1
    assert len(rules) == nleaves
    def perm_rule(f, perm):
        mp_ = lambda m: sum(1 << perm[v] for v in range(n) if m >> v & 1)
        g = [0] * (1 << n)
        for X in range(1 << n): g[mp_(X)] = mp_(f[X])
        return tuple(g)
    canon = {min(perm_rule(f, p) for p in syms) for f in rules}
    print('subtree stats (summed over jobs):', tot, 'pruned branches with exact certificates', tot['cert2'] + tot['cert3'] + tot['lp_farkas'], flush=True)
    symmetry = 'up to weight-preserving symmetry of' if name.startswith('g6:') else 'up to dihedral symmetry of'
    print('generic max-a rules', len(rules), symmetry, name, len(canon), 'time', round(time.time() - t0), flush=True)
    json.dump([list(f) for f in sorted(canon)], open(args.out, 'w'))

if __name__ == '__main__':
    main()
