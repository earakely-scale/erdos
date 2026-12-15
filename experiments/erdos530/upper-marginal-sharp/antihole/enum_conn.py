"""enum_fast.py with branching only at CONNECTED subsets X (t-f349ff0cff, for C11): same DFS, sample points, exact
certificates, jobs and output file as enum_fast.py, but the levels are the branching subsets X with G[X] connected.
Why this loses nothing (Lemma CC of NOTES.md §8): for a > 0 the maximum-a-weight independent subset of X is the union
of the maximum-a-weight independent subsets of the components of G[X] (independence and weight split over the
components), and it is unique iff it is unique on every component. So a vector a that is generic on every connected
X is generic on every X, and its choices at the connected X determine f(X) for all X. Hence the leaves (choice
vectors at connected X, each with an exact integer witness a) are in bijection with the generic maximum-a rules.
The final phase rebuilds each leaf's full rule from its witness a over EVERY X with more than one maximal
independent subset (strict argmax, exact int64), asserts it agrees with the leaf's choices at the connected X,
and runs in --workers processes (numpy, uint16 rules, so n <= 16). The output (sorted orbit minima over the
graph's symmetries) is byte-identical to enum_fast.py's: on C9 it reproduces logs/rules_C9.json (sha256 in §7).
On C11 the levels drop from 1 849 branching subsets to 100 connected ones (the 99 arcs of 2..10 vertices and V).
Usage: python3 enum_conn.py C11 OUT [--workers 3] [--split 22] [--jobs DIR] [--samples 60000]"""
import sys, os, json, time, argparse
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from graphs import graph
if not __debug__: raise RuntimeError("run with assertions enabled")
ap = argparse.ArgumentParser()
ap.add_argument('name'); ap.add_argument('out')
ap.add_argument('--workers', type=int, default=1)
ap.add_argument('--split', type=int, default=None, help='job depth (number of branching subsets fixed per job)')
ap.add_argument('--jobs', default=None, help='job directory (default jobs/<name> beside this script)')
ap.add_argument('--samples', type=int, default=60000)
ap.add_argument('--seed', type=int, default=1)
args = ap.parse_args()
name = args.name
graph_data = graph(name)
n, adj, I, _, syms = graph_data
import numpy as np
from scipy.optimize import linprog

def maximal_in(X):
    c = [S for S in I if not S & ~X]
    return [S for S in c if not any(T != S and (T & S) == S for T in c)]
order = sorted(range(1 << n), key=lambda X: (bin(X).count('1'), X))
MX = {X: maximal_in(X) for X in order}
def connected(X):
    seen = X & -X; grow = seen
    while grow:
        nb = 0
        for u in range(n):
            if grow >> u & 1: nb |= adj[u]
        grow = nb & X & ~seen; seen |= grow
    return seen == X
branch_all = [X for X in order if len(MX[X]) > 1]
branch = [X for X in branch_all if connected(X)]
B = len(branch)
sys.setrecursionlimit(max(sys.getrecursionlimit(), 2 * B + 1000))   # descend() recurses once per branching subset (C11: 1849)
split = args.split if args.split is not None else min(B, 2 * n)
if n > 16: ap.error('uint16 rules need n <= 16')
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
    # ---- merge, exact re-check of every leaf over every X, symmetry classes (parallel) ----
    W = args.workers; chunks = [jobs[i::W * 8] for i in range(W * 8)]
    tot = dict.fromkeys(stats, 0); digests = set(); canon = {}; nleaves = 0
    import multiprocessing as mp
    with mp.get_context('fork').Pool(W) as pool:
        for cnt, (t, dg, cn, nl) in enumerate(pool.imap_unordered(merge_chunk, chunks)):
            for key in tot: tot[key] += t[key]
            digests |= dg; canon.update(cn); nleaves += nl
            print('merge chunk', cnt + 1, '/', len(chunks), 'leaves so far', nleaves, round(time.time() - t0), 's', flush=True)
    assert len(digests) == nleaves                     # distinct leaves give distinct rules
    print('subtree stats (summed over jobs):', tot, 'pruned branches with exact certificates', tot['cert2'] + tot['cert3'] + tot['lp_farkas'], flush=True)
    orb = {}
    for c, size in canon.items(): orb[size] = orb.get(size, 0) + 1
    assert sum(size * m for size, m in orb.items()) == nleaves, 'orbit sizes must sum to the rule count'
    print('branching X', len(branch_all), 'connected branching X (levels)', B)
    print('orbit sizes {size: classes}', dict(sorted(orb.items())), 'sum', sum(size * m for size, m in orb.items()))
    symmetry = 'up to weight-preserving symmetry of' if name.startswith('g6:') else 'up to dihedral symmetry of'
    print('generic max-a rules', nleaves, symmetry, name, len(canon), 'time', round(time.time() - t0), flush=True)
    json.dump([np.frombuffer(c, dtype='>u2').tolist() for c in sorted(canon)], open(args.out, 'w'))

# exact full-rule rebuild: for every X with > 1 maximal independent subset, the strict argmax of a over MX[X]
IARR = np.array(I, dtype=np.int64)
IVEC = np.array([vec(S) for S in I], dtype=np.int64)
IPOS = {S: t for t, S in enumerate(I)}
FLAT = np.array([IPOS[S] for X in branch_all for S in MX[X]], dtype=np.int64)
SIZES = np.array([len(MX[X]) for X in branch_all], dtype=np.int64)
STARTS = np.cumsum(SIZES) - SIZES
BALL = np.array(branch_all, dtype=np.int64)
BASE = np.array([MX[X][0] for X in range(1 << n)], dtype=np.int64)
PMS = [np.array([sum(1 << p[v] for v in range(n) if m >> v & 1) for m in range(1 << n)], dtype=np.int64) for p in syms]
CIDX = np.array([branch_all.index(X) for X in branch], dtype=np.int64)

def full_rule(a):
    wI = IVEC @ np.array(a, dtype=np.int64)
    vals = wI[FLAT]
    top = np.repeat(np.maximum.reduceat(vals, STARTS), SIZES)
    eq = vals == top
    assert (np.add.reduceat(eq.astype(np.int64), STARTS) == 1).all(), 'witness not strict at some X'
    f = BASE.copy(); f[BALL] = IARR[FLAT[eq]]
    return f

def merge_chunk(chunk):
    t = dict.fromkeys(stats, 0); dg = set(); cn = {}; nl = 0
    import hashlib
    for k, ch, w in chunk:
        J = json.load(open(os.path.join(jobdir, 'job_%05d.json' % k)))
        assert J['job'] == k and J['prefix'] == ch
        for key in t: t[key] += J['stats'][key]
        for choice, a in J['leaves']:
            assert len(choice) == B and choice[:len(ch)] == ch and all(x >= 1 for x in a)
            f = full_rule(a)
            got = f[BALL[CIDX]]
            assert all(int(got[i]) == MX[X][choice[i]] for i, X in enumerate(branch)), 'leaf choice differs from witness'
            dg.add(hashlib.sha256(f.astype('>u2').tobytes()).digest()); nl += 1
            imgs = set()
            for pm in PMS:
                g = np.empty_like(f); g[pm] = pm[f]; imgs.add(g.astype('>u2').tobytes())
            cn[min(imgs)] = len(imgs)
    return t, dg, cn, nl

if __name__ == '__main__':
    main()
