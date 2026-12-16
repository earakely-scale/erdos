"""Census of #530 terminal graphs (t-a556ec22f7): Sidon target -> first container -> second reduction at
L1 = ceil(m^(1/4)) -> outer container F1 ∪ U1 -> final refinement at L (the chain's ceil(m^(1/8)) and free L = 3..6).
For each terminal graph prints census.hperfect_report.  Usage: python3 -I run_census.py M [M ...]"""
import json, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from chain import stages, refine  # noqa: E402
from sidon import targets  # noqa: E402
from census import hperfect_report  # noqa: E402


def main():
    for M in map(int, sys.argv[1:]):
        m = math.sqrt(M)
        Lc = math.ceil(m ** 0.125)
        for name, I in targets(M):
            t0 = time.time()
            s = stages(M, I)
            head = dict(M=M, target=name, I=len(I), h=s['h'], C1=len(s['C1']), rec=len(s['rec']), L1=s['L1'],
                        F1=len(s['F1']), U1=len(s['U1']), C2=len(s['C2']))
            adj1 = {v: set() for v in s['U1']}
            for e in s['E1']:
                a, b = tuple(e); adj1[a].add(b); adj1[b].add(a)
            r = hperfect_report(set(s['U1']), adj1)
            print(json.dumps(dict(head, stage='second', L=s['L1'], **r)), flush=True)
            for L in sorted({Lc, 3, 4, 5, 6}):
                U, adj, F, E, origin, steps, nq = refine(s['C2'], I, L)
                r = hperfect_report(set(U), adj)
                print(json.dumps(dict(head, stage='final', L=L, chainL=(L == Lc), F=len(F), quads=nq, **r)), flush=True)
            print(f"# {M} {name} {time.time() - t0:.1f}s", flush=True)


if __name__ == "__main__":
    main()
