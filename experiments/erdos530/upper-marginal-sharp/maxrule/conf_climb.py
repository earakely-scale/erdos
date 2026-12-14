#!/usr/bin/env python3
"""NOTES §12: adversarial hill-climb over ALL maximum rules (and over pi) MINIMIZING s* of conf_repair.py.
Args: seed starts iters [graphs...]"""
import sys, random
from maxrule_lp import setup, rand_rule
from climb_obstr_graphs import OBS
from conf_repair import pconf, best_s

def sval(n, adj, f, pi): return best_s(n, f, pi, pconf(n, adj, f, pi))[0]

rng = random.Random(int(sys.argv[1])); starts = int(sys.argv[2]); iters = int(sys.argv[3])
for name in (sys.argv[4:] or list(OBS)):
    n, E = OBS[name]; adj, M, A = setup(n, E); multi = [X for X in M if len(M[X]) > 1]
    worst = (9, None)
    for s in range(starts):
        pi = [rng.choice([0.03, 0.1, 0.3, 0.5, 0.7, 0.9, rng.random()]) for _ in range(n)]
        f = rand_rule(M, rng); cur = sval(n, adj, f, pi)
        for _ in range(iters):
            if multi and rng.random() < 0.7:
                X = rng.choice(multi); old = f[X]; f[X] = rng.choice([I for I in M[X] if I != old])
                v = sval(n, adj, f, pi)
                if v <= cur + 1e-12: cur = v
                else: f[X] = old
            else:
                i = rng.randrange(n); old = pi[i]; pi[i] = min(0.99, max(0.01, old * (1 + rng.gauss(0, 0.3))))
                v = sval(n, adj, f, pi)
                if v <= cur + 1e-12: cur = v
                else: pi[i] = old
        if cur < worst[0]: worst = (cur, [round(x, 3) for x in pi])
    print(f'{name}: adversarial min s* = {worst[0]:.5f} at pi={worst[1]}', flush=True)
