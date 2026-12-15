"""Integer weights realizing each stored rule class (for split_check.py --weights).

For each rule f in a ../cmax/logs/rulesN.json file, an LP (scipy, used only to PROPOSE weights)
finds a >= 1 with a(f(Y)) >= a(J) + 1 for every Y and every independent J of Y other than f(Y).
The proposal is scaled by 10 and rounded; split_check.py --weights then rebuilds the rule from
these integers with the exact arc DP and asserts that it equals the stored f[Y] for every Y.
Usage: python3 class_weights.py N RULES.json OUT.json"""
import sys, json, argparse
import numpy as np
from scipy.optimize import linprog

if not __debug__:
    raise RuntimeError("run without -O: the checks use assert")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('n', type=int)
    p.add_argument('rules')
    p.add_argument('out')
    args = p.parse_args()
    n = args.n
    full = (1 << n) - 1
    rot = lambda m: ((m >> 1) | (m << (n - 1))) & full
    indep = [J for J in range(1 << n) if J & rot(J) == 0]
    rules = json.load(open(args.rules))
    out = []
    for i, f in enumerate(rules):
        assert len(f) == 1 << n
        rows = []
        for Y in range(1 << n):
            for J in indep:
                if J & ~Y == 0 and J != f[Y]:
                    rows.append([((J >> v) & 1) - ((f[Y] >> v) & 1) for v in range(n)])
        res = linprog(np.ones(n), A_ub=np.array(rows, dtype=float), b_ub=-np.ones(len(rows)),
                      bounds=[(1, None)] * n, method='highs')
        assert res.status == 0, (i, res.message)
        out.append([int(round(10 * x)) for x in res.x])
    json.dump(out, open(args.out, 'w'))
    print(f'{len(out)} weight vectors written to {args.out}')


if __name__ == '__main__':
    main()
