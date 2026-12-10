"""Greedy maximal shift intervals for one center, against the bisection count.

Usage: python3 -B greedy.py n:i[:cut,...] ...
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
args = sys.argv[1:]
import sample as T  # noqa: E402

def ok(n, i, lo, hi, cuts, limit):
    return T.python_cost(n, i, T.local_row(n, i, lo, hi), cuts) <= limit

for spec in args:
    p = spec.split(':'); n, i = int(p[0]), int(p[1])
    cuts = [int(x) for x in p[2].split(',')] if len(p) > 2 and p[2] else []
    limit = ((n - T.C.MESH * T.C.BETA) * T.C.DIAGONAL * T.C.CHARGE_UNIT**2).__floor__()
    N = T.nshifts(n); lo = 0; out = []
    while lo < N:
        a, b = lo, N - 1          # largest hi with ok(lo, hi); ok is monotone in hi
        while a < b:
            mid = (a + b + 1) // 2
            if ok(n, i, lo, mid, cuts, limit): a = mid
            else: b = mid - 1
        assert ok(n, i, lo, a, cuts, limit)
        out.append((lo, a)); lo = a + 1
    print(f"n={n} i={i} greedy={len(out)} bisection={len(T.leaves(n, i, cuts))} {out}", flush=True)
