"""MOBTERM_LK35: the cap-5 four-set LP of MOBTERM_LK22 §3 is FEASIBLE (k = 11 Möbius core, L = 10).
Run python3 -IB mobterm_lk35.py.

Imports mobterm_lk15 and mobterm_lk19 unchanged and rebuilds LK19's system exactly as mobterm_lk22 does
(rows = heavy non-edges p with pool load >= T4, excess e_p; LK15's pool of four-sets).  It reads the
rational point x = X/10^6 (mobterm_lk35_X5.txt, keyed by the pair's two sites; LK22's point raised on
47 pairs) and checks in integer arithmetic, with b_v = 5 - deg_G(v):
  0 < X_f <= 10^6 only on pool pairs (both ends with b > 0);  sum_{f ∋ v} X_f <= b_v 10^6 for every site v;
  q_Q = min(10^6, sum_{f ⊂ Q} X_f) recomputed for every pool four-set Q, and
  sum_{Q ∋ p} q_Q >= e_p 10^6 for every one of the 4,639 rows p.
So (x, q) is a feasible point of the four-set LP.  It also re-checks the union-bound LP rows A x >= e.
No solver is used.  All arithmetic is integer.
"""
import resource
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
import numpy as np

import mobterm_lk15
import mobterm_lk19

CAP = 5
DEN = 10 ** 6
X_FILE = HERE / "mobterm_lk35_X5.txt"
X22_FILE = HERE / "mobterm_lk22_X5.txt"


def read_point(path, pairs, idx, n):
    X = np.zeros(len(pairs), dtype=np.int64)
    for line in path.read_text().splitlines():
        a, c, x = map(int, line.split())
        i, j = sorted((idx[a], idx[c]))
        k = int(np.searchsorted(pairs, i * n + j))
        assert k < len(pairs) and pairs[k] == i * n + j and X[k] == 0
        assert 0 < x <= DEN
        X[k] = x
    return X


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    sites, D, E, T4, cand_v = mobterm_lk15.setup()
    n = len(sites)
    idx = {v: i for i, v in enumerate(sites)}
    cand, npool, quads = mobterm_lk15.build_pool(sites, E, cand_v)
    pairs, L, ex, A, ncand, maxload = mobterm_lk19.system(sites, E, T4, cand, quads)
    R = len(L)
    assert A.dtype == np.int64 and ex.dtype == np.int64
    print(f"LK19 system: {R} rows, total excess {int(ex.sum())}, {len(pairs)} pool pairs, "
          f"{len(quads)} pool four-sets", flush=True)
    deg = Counter(v for e in E for v in e)
    b = np.array([CAP - deg[v] for v in sites], dtype=np.int64)
    assert b.min() >= 1
    pi, pj = pairs // n, pairs % n
    X = read_point(X_FILE, pairs, idx, n)
    X22 = read_point(X22_FILE, pairs, idx, n)
    nz = np.nonzero(X)[0]
    assert ((b[pi[nz]] > 0) & (b[pj[nz]] > 0)).all()
    assert (X >= X22).all()                        # LK22's point, only raised
    vd = np.zeros(n, dtype=np.int64)
    np.add.at(vd, pi[nz], X[nz])
    np.add.at(vd, pj[nz], X[nz])
    assert (vd <= b * DEN).all()
    print(f"point: x = X/{DEN} on {len(nz)} pairs ({int((X == DEN).sum())} at x=1), sum x = {int(X.sum())}/{DEN}; "
          f"differs from LK22's point on {int((X != X22).sum())} pairs (raised by {int((X - X22).sum())}/{DEN} "
          f"in total); vertex budget used {int(vd.sum())}/{DEN} of {int(b.sum()) * DEN}/{DEN}, "
          f"{int((vd == b * DEN).sum())} sites saturated; 0 <= x <= 1 and every site budget hold", flush=True)
    assert int(A.data.max()) * DEN * 6 * len(nz) < 2 ** 62     # no int64 overflow below
    row = A @ X
    assert row.dtype == np.int64 and (row >= ex * DEN).all()
    print(f"union-bound LP rows: all {R} met (min slack {int((row - ex * DEN).min())}/{DEN})", flush=True)
    # the exact four-set model
    codes = np.stack([quads[:, s] * n + quads[:, t] for s in range(4) for t in range(s + 1, 4)], axis=1)
    inv = np.searchsorted(pairs, codes)
    assert (pairs[inv] == codes).all()
    del codes
    q = np.minimum(DEN, X[inv].sum(axis=1))
    assert q.dtype == np.int64 and q.min() >= 0
    lid = np.full(len(pairs), -1, dtype=np.int64)
    lid[L] = np.arange(R)
    kill = np.zeros(R, dtype=np.int64)
    for s in range(6):
        r = lid[inv[:, s]]
        mk = r >= 0
        np.add.at(kill, r[mk], q[mk])
    slack = kill - ex * DEN
    nshort = int((slack < 0).sum())
    print(f"four-set model: q_Q = min(1, sum x_f) on all {len(quads)} four-sets; {R - nshort} of {R} rows met, "
          f"{nshort} short; min slack {int(slack.min())}/{DEN}, {int((slack == 0).sum())} rows tight; "
          f"{int((q == DEN).sum())} four-sets at q = 1", flush=True)
    assert nshort == 0
    print(f"Answer: the cap-{CAP} four-set LP is FEASIBLE, so no Farkas certificate of the four-set LP rules out "
          f"Δ(H) <= {CAP}; deciding cap {CAP} needs integrality or added cuts", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
