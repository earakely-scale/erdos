#!/usr/bin/env python3
"""Parallel version of enum_fast.py's final phase (merge, exact re-check of every leaf, symmetry classes).

Reads the finished job files of `enum_fast.py NAME OUT --jobs DIR` (all jobs must be done) and writes the same
OUT (sorted list of canonical rules, each a list of f(X) over X = 0 .. 2^n - 1) as enum_fast.py would.
The per-leaf checks are enum_fast's, verbatim: the job prefix matches, every weight is >= 1, and the integer
point realises every choice strictly (exact integers). Rules are kept as bytes (n <= 8) to bound memory.
For n > 8 (or with --wide) each rule is kept as big-endian 2-byte values ('>u2', masks < 2^16) and the symmetry
minimum is taken with numpy over all symmetries at once; '>u2' bytes sort as the value sequences do, so OUT is the
same sorted list (checked: --wide reproduces the byte path's OUT on C5K2 and C5K3, NOTES.md §5f).
It does not run the search: it needs the finished jobs directory of enum_fast.py (whose own final phase does the
same work in one process, about an hour for W8). Checked: on W6 its output is byte-identical to enum_fast.py's
(2070 rules, 207 classes, logs/merge_W6_check.log).
Usage: python3 merge_par.py NAME OUT --jobs DIR [--workers 4]"""
import sys, os, json, time, argparse
from multiprocessing import get_context
if not __debug__: raise RuntimeError("run with assertions enabled")
ap = argparse.ArgumentParser()
ap.add_argument('name'); ap.add_argument('out')
ap.add_argument('--jobs', required=True)
ap.add_argument('--workers', type=int, default=4)
ap.add_argument('--wide', action='store_true', help="use the 2-byte path (automatic for n > 8)")
ap.add_argument('--antihole', default=os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'antihole')))
args = ap.parse_args()
sys.path.insert(0, args.antihole)
from graphs import graph
n, adj, I, _, syms = graph(args.name)
if n > 16: ap.error('the 2-byte encoding needs n <= 16')
WIDE = n > 8 or args.wide

def maximal_in(X):
    c = [S for S in I if not S & ~X]
    return [S for S in c if not any(T != S and (T & S) == S for T in c)]
order = sorted(range(1 << n), key=lambda X: (bin(X).count('1'), X))
MX = {X: maximal_in(X) for X in order}
branch = [X for X in order if len(MX[X]) > 1]
B = len(branch)
PM = [[sum(1 << p[v] for v in range(n) if m >> v & 1) for m in range(1 << n)] for p in syms]

def perm_rule(f, pm):
    g = bytearray(1 << n)
    for X in range(1 << n): g[pm[X]] = pm[f[X]]
    return bytes(g)

if WIDE:
    import numpy as np
    PMA = np.array(PM, dtype=np.int64)                 # (symmetries, 2^n)
    GI = np.arange(len(PM))[:, None]

    def canon_wide(r):
        """min over symmetries of perm_rule(r, pm), each as '>u2' bytes: G[k, pm_k[X]] = pm_k[r[X]]"""
        G = np.empty_like(PMA)
        G[GI, PMA] = PMA[:, r]
        G = G.astype('>u2')
        return min(G[k].tobytes() for k in range(len(PM)))


def work(chunk):
    tot = {}; rules = []; canon = set(); nleaves = 0
    for k, ch in chunk:
        J = json.load(open(os.path.join(args.jobs, 'job_%05d.json' % k)))
        assert J['job'] == k and J['prefix'] == ch
        for key, v in J['stats'].items(): tot[key] = tot.get(key, 0) + v
        for choice, a in J['leaves']:
            assert len(choice) == B and choice[:len(ch)] == ch and all(x >= 1 for x in a)
            for i, X in enumerate(branch):         # exact: the integer point realises every choice strictly
                M = MX[X]; wS = sum(a[u] for u in range(n) if M[choice[i]] >> u & 1)
                assert all(wS > sum(a[u] for u in range(n) if T >> u & 1) for T in M if T != M[choice[i]])
            f = {X: MX[X][choice[i]] for i, X in enumerate(branch)}
            if WIDE:
                ra = np.array([f.get(X, MX[X][0]) for X in range(1 << n)], dtype=np.int64)
                rules.append(ra.astype('>u2').tobytes()); nleaves += 1
                canon.add(canon_wide(ra))
                continue
            r = bytes(f.get(X, MX[X][0]) for X in range(1 << n))
            rules.append(r); nleaves += 1
            canon.add(min(perm_rule(r, pm) for pm in PM))
    return tot, rules, canon, nleaves

if __name__ == '__main__':
    t0 = time.time()
    front = json.load(open(os.path.join(args.jobs, 'frontier.json')))
    jobs = [(k, ch) for k, (ch, w) in enumerate(front)]
    missing = [k for k, _ in jobs if not os.path.exists(os.path.join(args.jobs, 'job_%05d.json' % k))]
    if missing: sys.exit('%d jobs not finished, e.g. %s' % (len(missing), missing[:5]))
    W = args.workers; chunks = [jobs[i::W * 8] for i in range(W * 8)]
    tot = {}; allrules = set(); canon = set(); nleaves = 0
    with get_context('fork').Pool(W) as pool:
        for cnt, (t, rs, cn, nl) in enumerate(pool.imap_unordered(work, chunks)):
            for key, v in t.items(): tot[key] = tot.get(key, 0) + v
            allrules.update(rs); canon |= cn; nleaves += nl
            print('chunk', cnt + 1, '/', len(chunks), 'leaves so far', nleaves, round(time.time() - t0), 's', flush=True)
    assert len(allrules) == nleaves
    print('jobs', len(jobs), 'branching X', B)
    print('subtree stats (summed over jobs):', tot, 'pruned branches with exact certificates', tot['cert2'] + tot['cert3'] + tot['lp_farkas'], flush=True)
    symmetry = 'up to weight-preserving symmetry of' if args.name.startswith('g6:') else 'up to dihedral symmetry of'
    print('generic max-a rules', nleaves, symmetry, args.name, len(canon), 'time', round(time.time() - t0), flush=True)
    if WIDE: json.dump([np.frombuffer(f, dtype='>u2').tolist() for f in sorted(canon)], open(args.out, 'w'))
    else: json.dump([list(f) for f in sorted(canon)], open(args.out, 'w'))
