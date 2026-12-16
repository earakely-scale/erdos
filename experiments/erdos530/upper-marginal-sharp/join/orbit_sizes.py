"""Orbit sizes of a C5 v K<m> class list under its 10 m! symmetries (rim dihedral x S_m) -> labelled rule count (§5f).
Usage: python3 -B orbit_sizes.py RULES.json m      (RULES.json uncompressed, e.g. gunzip -c logs/rules_exact_C5K4.json.gz)
Prints the stabilizer-size histogram and the sum of the orbit sizes 10 m!/|stabilizer|."""
import itertools, json, sys, collections
import numpy as np
if not __debug__: raise SystemExit('run without -O: the checks are asserts')
M = int(sys.argv[2])
R = np.asarray(json.load(open(sys.argv[1])), dtype=np.int16)
assert R.shape[1] == 1 << (5 + M)
syms = []
for r in range(5):
    for sw in itertools.permutations(range(5, 5 + M)):
        for refl in (False, True):
            syms.append([((r - v) if refl else (v + r)) % 5 for v in range(5)] + list(sw))
G = 10 * [1, 1, 2, 6, 24][M]; assert len({tuple(p) for p in syms}) == G
stab = np.zeros(len(R), dtype=np.int64)
for p in syms:
    P = np.array([sum(1 << p[v] for v in range(5 + M) if m >> v & 1) for m in range(1 << (5 + M))], dtype=np.int16)
    Pinv = np.argsort(P)
    img = P[R[:, Pinv]]
    stab += (img == R).all(axis=1)
assert (G % stab == 0).all()
orb = G // stab
print('classes', len(R), 'stabilizer sizes', dict(sorted(collections.Counter(stab.tolist()).items())),
      'labelled rules', int(orb.sum()))
