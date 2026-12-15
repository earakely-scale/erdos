#!/usr/bin/env python3
"""Independent sampled check of the W8 (= 7-wheel W₇) class list: build maximum-weight rules from random weight
vectors straight from the definition (no enumerator code) and check that each one's class is in the list.

W₇: rim 0..6 (i ~ i±1 mod 7), hub 7 adjacent to every rim vertex. For weights a > 0 in general position, f_a(X) is the
maximum-a-weight independent subset of X. Its class is the minimum over the 14 rim symmetries (hub fixed) of the
relabelled rule, the same canonical form as enum_fast.py / merge_par.py. Integer weights in [1, 10^9]; a draw with a
weight tie between two maximal candidates is redrawn, so every sampled rule is generic.
Usage: python3 indep_sample_W8.py RULES.json[.gz] [--samples 5000] [--seed 530]"""
import argparse, gzip, json, random
if not __debug__:
    raise RuntimeError("run with assertions enabled")
ap = argparse.ArgumentParser()
ap.add_argument('rules')
ap.add_argument('--samples', type=int, default=5000)
ap.add_argument('--seed', type=int, default=530)
args = ap.parse_args()
if args.samples < 1:
    ap.error('--samples must be >= 1')
n = 8
adj = [0] * n
for i in range(7):
    for j in ((i + 1) % 7, (i - 1) % 7, 7):
        adj[i] |= 1 << j; adj[j] |= 1 << i
indep = [S for S in range(1 << n) if all(not (adj[u] & S) for u in range(n) if S >> u & 1)]
assert len(indep) == 30
subs = {X: [S for S in indep if S & ~X == 0] for X in range(1 << n)}
perms = []
for r in range(7):
    for refl in (False, True):
        perms.append([((r - v) if refl else (v + r)) % 7 for v in range(7)] + [7])
for p in perms:
    assert all((adj[p[i]] >> p[j] & 1) == (adj[i] >> j & 1) for i in range(n) for j in range(n))
pmask = [[sum(1 << p[v] for v in range(n) if m >> v & 1) for m in range(1 << n)] for p in perms]

def canon(f):
    best = None
    for pm in pmask:
        g = [0] * (1 << n)
        for X in range(1 << n):
            g[pm[X]] = pm[f[X]]
        g = tuple(g)
        if best is None or g < best:
            best = g
    return best

op = gzip.open if args.rules.endswith('.gz') else open
with op(args.rules, 'rt') as fh:
    classes = set(tuple(f) for f in json.load(fh))
print('class list', len(classes), 'classes', flush=True)
rng = random.Random(args.seed)
seen = set(); missing = 0; redraws = 0
for s in range(args.samples):
    while True:
        a = [rng.randint(1, 10 ** 9) for _ in range(n)]
        f = []; tie = False
        for X in range(1 << n):
            ws = sorted(((sum(a[u] for u in range(n) if S >> u & 1), S) for S in subs[X]), reverse=True)
            if len(ws) > 1 and ws[0][0] == ws[1][0]:
                tie = True; break
            f.append(ws[0][1])
        if not tie:
            break
        redraws += 1
    c = canon(f)
    seen.add(c)
    if c not in classes:
        missing += 1
        print('MISSING class for a =', a, flush=True)
print(f'{args.samples} samples (seed {args.seed}, {redraws} redraws for ties): {len(seen)} distinct classes, missing from the list: {missing}')
print('PASS' if missing == 0 else 'FAIL')
raise SystemExit(0 if missing == 0 else 1)
