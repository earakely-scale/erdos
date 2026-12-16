"""Census of #530 terminal graphs (t-a556ec22f7): Sidon target -> first container -> second reduction at
L1 = ceil(m^(1/4)) -> outer container F1 ∪ U1 -> final refinement at L (the chain's ceil(m^(1/8)) and free L = 3..6).
For each terminal graph prints census.hperfect_report. See --help for single-target runs and preflight."""
import argparse
import hashlib
import json
import math
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import census  # noqa: E402
import chain  # noqa: E402
import fastrefine  # noqa: E402
import sidon  # noqa: E402


def selected_targets(M, target, draw):
    if target is None and draw is None:
        for index, (name, points) in zip((None, None, 0, 1), sidon.targets(M), strict=True):
            yield name, index, points
        return

    if target in ('singer', 'bose'):
        # sidon.targets uses primes below 200. Construct only the requested field.
        singer = target == 'singer'
        for p in range(199, 1, -1):
            order = p * p + (p + 1 if singer else -1)
            if order <= M and all(p % d for d in range(2, math.isqrt(p) + 1)):
                construct = sidon.singer if singer else sidon.bose_chowla
                points, n = construct(p)
                yield f"{construct.__name__}(p={p}, n={n})", None, [x + 1 for x in points]
                return
        raise ValueError(f"no {target} target fits in [1, {M}]")

    if draw is None:
        draw = {'greedy0': 0, 'greedy1': 1}[target]
    rng = random.Random(530)
    for _ in range(draw):
        sidon.greedy_sidon(M, rng)
    yield f"greedy(seed=530, #{draw})", draw, sidon.greedy_sidon(M, rng)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('M', type=int, nargs='*', help='size of the interval [1, M]')
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--target', choices=('singer', 'bose', 'greedy0', 'greedy1'),
                           help='run one of the four standard targets')
    selection.add_argument('--greedy-draw', type=int, metavar='K',
                           help='run greedy draw K (zero-based) from seed 530')
    parser.add_argument('--preflight-only', action='store_true',
                        help='write input records to stdout and stop before the chain')
    args = parser.parse_intermixed_args()
    if args.greedy_draw is not None and args.greedy_draw < 0:
        parser.error('--greedy-draw must be nonnegative')
    for M in args.M:
        if M < 1:
            parser.error('M must be positive')
        if M < 7 and args.greedy_draw is None and args.target in (None, 'singer'):
            parser.error('the smallest Singer target requires M >= 7')
        if M < 3 and args.target == 'bose':
            parser.error('the smallest Bose–Chowla target requires M >= 3')
        m = math.sqrt(M)
        h = math.ceil(m ** 0.875)  # same sample size as chain.stages
        Lc = math.ceil(m ** 0.125)
        for name, draw, I in selected_targets(M, args.target, args.greedy_draw):
            assert sidon.is_sidon(I) and 1 <= min(I) and max(I) <= M, name
            encoded = ','.join(map(str, sorted(I))).encode('ascii')
            record = dict(M=M, target=name, draw=draw, I=len(I), h=h,
                          sha256_12=hashlib.sha256(encoded).hexdigest()[:12], admissible=len(I) >= h)
            if not record['admissible']:
                record['status'] = 'skipped: |I| < h'
            print(json.dumps(record), file=sys.stdout if args.preflight_only else sys.stderr, flush=True)
            if args.preflight_only or not record['admissible']:
                continue
            t0 = time.time()
            s = chain.stages(M, I)
            assert s['h'] == h
            head = dict(M=M, target=name, I=len(I), h=s['h'], C1=len(s['C1']), rec=len(s['rec']), L1=s['L1'],
                        F1=len(s['F1']), U1=len(s['U1']), C2=len(s['C2']))
            adj1 = {v: set() for v in s['U1']}
            for e in s['E1']:
                a, b = tuple(e); adj1[a].add(b); adj1[b].add(a)
            r = census.hperfect_report(set(s['U1']), adj1)
            print(json.dumps(dict(head, stage='second', L=s['L1'], **r)), flush=True)
            for L in sorted({Lc, 3, 4, 5, 6}):
                U, adj, F, E, origin, steps, nq = fastrefine.refine(s['C2'], I, L)
                r = census.hperfect_report(set(U), adj)
                print(json.dumps(dict(head, stage='final', L=L, chainL=(L == Lc), F=len(F), quads=nq, **r)), flush=True)
            print(f"# {M} {name} {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
