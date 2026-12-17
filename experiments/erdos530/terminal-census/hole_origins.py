"""Name the induced odd holes of a target's stage-2 graph (G[U1] after the second reduction) and the rule behind each edge.

Usage: python3 -IB hole_origins.py --target singer 40000      (or --greedy-draw 18; same targets as run_census.py)

It repeats chain.stages step by step (same seed, same first reduction, same refine at L1), keeping refine's
edge-origin tags, which chain.stages drops. Tags: '2no' / '4no' = heavy pair outside I (no (T5) relation needed);
('3yes', v) = edge between the other two points of a triple through the recorded point v (the triple is an
additive quadruple {u, v, a, b} minus a point u recorded earlier, so a + b = u + v or |a - b| = |u - v|; every such u in F is listed);
('4yes', (p, q)) = edge {a, b} with {p, q, a, b} an additive quadruple and the pair p, q recorded,
so a + b = p + q (sum) or |a - b| = |p - q| (difference). Prints one JSON line per hole, then per edge.
"""
import argparse
import json
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import census  # noqa: E402
import chain  # noqa: E402
import fastrefine  # noqa: E402
from run_census import selected_targets  # noqa: E402


def relation(a, b, tag, F):
    if tag in ('2no', '4no'):
        return 'heavy pair, not in I'
    kind, src = tag
    if kind == '3yes':
        # the triple {src, a, b} came from an additive quadruple {u, src, a, b} with u recorded earlier (el5)
        v = src
        rel = []
        for u in sorted(F):
            if u == v:
                continue
            if a + b == u + v:
                rel.append(f'sum: {a} + {b} = {u} + {v} = {a + b}')
            if abs(a - b) == abs(u - v):
                rel.append(f'difference: |{a} - {b}| = |{u} - {v}| = {abs(a - b)}')
        assert rel, (a, b, tag)
        return f'triple through recorded {v}; ' + '; '.join(rel)
    p, q = src
    rel = []
    if a + b == p + q:
        rel.append(f'sum: {a} + {b} = {p} + {q} = {a + b}')
    if abs(a - b) == abs(p - q):
        rel.append(f'difference: |{a} - {b}| = |{p} - {q}| = {abs(a - b)}')
    assert rel, (a, b, tag)
    return '; '.join(rel)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('M', type=int)
    ap.add_argument('--target', choices=['singer', 'bose', 'greedy0', 'greedy1'])
    ap.add_argument('--greedy-draw', type=int)
    ap.add_argument('--kmax', type=int, default=13)
    args = ap.parse_args()
    M = args.M
    m = math.sqrt(M)
    h = math.ceil(m ** 0.875)
    for name, _, I in selected_targets(M, args.target, args.greedy_draw):
        C1, T, rec = chain.first_reduction(M, I, h, random.Random(530))
        L1 = math.ceil(m ** 0.25)
        U1, adj1, F1, E1, origin1, steps1, nq1 = fastrefine.refine(C1, I, L1)
        print(json.dumps(dict(M=M, target=name, C1=len(C1), rec=len(rec), L1=L1, F1=len(F1), U1=len(U1),
                              e=len(E1))), flush=True)
        Iset = set(I)
        for H in census.holes(set(U1), adj1, args.kmax):
            if len(H) % 2 == 0:
                continue
            # walk the cycle from its minimum vertex towards its smaller neighbour
            s = min(H)
            cyc = [s, min(z for z in adj1[s] if z in H)]
            while len(cyc) < len(H):
                cyc.append(next(z for z in adj1[cyc[-1]] if z in H and z != cyc[-2]))
            print(json.dumps(dict(hole=len(H), cycle=cyc, in_I=[v for v in cyc if v in Iset])), flush=True)
            for a, b in zip(cyc, cyc[1:] + cyc[:1]):
                tag = origin1[frozenset((a, b))]
                print(json.dumps(dict(edge=[a, b], tag=tag if isinstance(tag, str) else [tag[0], tag[1]],
                                      relation=relation(a, b, tag, F1))), flush=True)


if __name__ == '__main__':
    main()
