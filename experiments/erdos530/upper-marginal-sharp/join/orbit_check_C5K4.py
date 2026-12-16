"""Cross-check the C5K4 fundamental-domain cut against full (uncut) enumeration jobs.
For every leaf of the given full jobs: some image under the 240 symmetries (rim dihedral x S4) has
the same rule (choice vector, recomputed from weights on all 497 branching subsets) as some leaf of
the cut enumeration. Also re-verifies every cut leaf's recorded choices against its weights (§5f).
Usage: python3 -B orbit_check_C5K4.py CUT_JOBS_DIR FULL_JOBS_DIR 458 1837 3222
Exits 0 (PASS) only if every full-job leaf has an image among the cut leaves; otherwise 1 (FAIL).
  CUT_JOBS_DIR: --jobs dir of `join_exact.py enumcut C5K4`; FULL_JOBS_DIR: job files of the §5e pilot block (§7)."""
import itertools, json, sys, glob
import numpy as np
if not __debug__: raise SystemExit('run without -O: the checks are asserts')
if len(sys.argv) < 4: raise SystemExit(__doc__)
cut_dir, full_dir, *ids = sys.argv[1:]
stable = sorted([0] + [1 << v for v in range(9)] + [(1 << v) | (1 << ((v + 2) % 5)) for v in range(5)])
bits = np.array([[(s >> v) & 1 for v in range(9)] for s in stable], dtype=np.int64)
branches = []
for subset in sorted(range(512), key=lambda x: (bin(x).count('1'), x)):
    allowed = [s for s in stable if s & subset == s]
    maximal = [stable.index(s) for s in allowed if not any(s != t and s & t == s for t in allowed)]
    if len(maximal) > 1:
        branches.append(maximal)
assert len(branches) == 497
def choices(A):
    sc = A.astype(np.int64) @ bits.T
    out = np.empty((len(A), 497), dtype=np.uint8)
    for b, mx in enumerate(branches):
        v = sc[:, mx]
        assert ((v == v.max(axis=1, keepdims=True)).sum(axis=1) == 1).all(), 'tie'
        out[:, b] = v.argmax(axis=1)
    return out
syms = []
for r in range(5):
    for sw in itertools.permutations(range(5, 9)):
        for refl in (False, True):
            syms.append([((r - v) if refl else (v + r)) % 5 for v in range(5)] + list(sw))
assert len({tuple(p) for p in syms}) == 240
cut = set(); ncut = 0
for f in sorted(glob.glob(cut_dir + '/job_*.json')):
    job = json.load(open(f))
    if not job['leaves']: continue
    ch, w = zip(*job['leaves'])
    rec = np.asarray(ch, dtype=np.uint8); got = choices(np.asarray(w))
    assert (rec == got).all(), f
    cut.update(map(bytes, got)); ncut += len(got)
if not ncut: raise SystemExit('FAIL: no cut leaves in %s' % cut_dir)
print('cut leaves', ncut, 'distinct rules', len(cut), 'recorded choices == recomputed: True')
tot = hit = 0
for i in ids:
    job = json.load(open(f'{full_dir}/job_{int(i):05d}.json'))
    ch, w = zip(*job['leaves']); A = np.asarray(w, dtype=np.int64)
    assert (np.asarray(ch, dtype=np.uint8) == choices(A)).all()
    found = np.zeros(len(A), dtype=bool)
    for p in syms:
        B = np.empty_like(A); B[:, p] = A          # B[p[v]] = A[v]
        found |= np.fromiter((bytes(r) in cut for r in choices(B)), dtype=bool, count=len(A))
    tot += len(A); hit += int(found.sum())
    print('full job', i, 'leaves', len(A), 'with an image among the cut leaves', int(found.sum()), flush=True)
print('total', tot, 'found', hit, 'MISSING', tot - hit)
if tot == 0 or hit != tot:
    raise SystemExit('FAIL: %s' % ('no full-job leaves to check' if tot == 0 else '%d leaves have no image among the cut leaves' % (tot - hit)))
print('PASS: every full-job leaf has an image among the cut leaves')
