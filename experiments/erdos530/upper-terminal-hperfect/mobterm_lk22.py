"""MOBTERM_LK22: the cap-5 union-bound covering LP of MOBTERM_LK19 is feasible with 0 <= x <= 1
(k = 11 Möbius core, L = 10), so no Farkas certificate of LK19's kind can rule out Δ(H) <= 5.
Run python3 -IB mobterm_lk22.py.

Imports mobterm_lk15 and mobterm_lk19 unchanged.  Rebuilds LK19's system (rows = heavy non-edges p with
pool load >= T4, excess e_p, matrix A[p,f]), reads the rational point x = X/10^6 (mobterm_lk22_X5.txt,
keyed by the pair's two sites) and checks in integer arithmetic, with b_v = 5 - deg_G(v):
  0 <= X_f <= 10^6;  X_f > 0 only on pool pairs with b_u, b_v > 0;
  sum_{f ∋ v} X_f <= b_v 10^6 for every site v;  sum_f A[p,f] X_f >= e_p 10^6 for every row p.
It then evaluates the same x in the exact four-set model (four-set Q counts min(1, sum_{f ⊂ Q} x_f)) and
reports, exactly, how far x is from that stronger system.  All arithmetic is integer.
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
X_FILE = HERE / "mobterm_lk22_X5.txt"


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
    print(f"LK19 system: {R} rows, total excess {int(ex.sum())}, {len(pairs)} pool pairs, A has {A.nnz} nonzeros",
          flush=True)
    deg = Counter(v for e in E for v in e)
    b = np.array([CAP - deg[v] for v in sites], dtype=np.int64)
    assert b.min() >= 1
    pi, pj = pairs // n, pairs % n
    # the rational point
    X = np.zeros(len(pairs), dtype=np.int64)
    for line in X_FILE.read_text().splitlines():
        a, c, x = map(int, line.split())
        i, j = sorted((idx[a], idx[c]))
        k = int(np.searchsorted(pairs, i * n + j))
        assert k < len(pairs) and pairs[k] == i * n + j and X[k] == 0
        assert 0 < x <= DEN
        X[k] = x
    nz = np.nonzero(X)[0]
    assert ((b[pi[nz]] > 0) & (b[pj[nz]] > 0)).all()
    vd = np.zeros(n, dtype=np.int64)
    np.add.at(vd, pi[nz], X[nz])
    np.add.at(vd, pj[nz], X[nz])
    assert (vd <= b * DEN).all()
    assert int(A.data.max()) * DEN * 6 * len(nz) < 2 ** 62     # no int64 overflow below
    row = A @ X
    assert row.dtype == np.int64 and (row >= ex * DEN).all()
    print(f"union-bound LP (cap {CAP}, 0<=x<=1): x = X/{DEN} on {len(nz)} pairs ({int((X == DEN).sum())} at x=1), "
          f"sum x = {X.sum()}/{DEN}; every row met (min slack {int((row - ex * DEN).min())}/{DEN}, "
          f"{int((row == ex * DEN).sum())} rows tight); vertex budget used {int(vd.sum())}/{DEN} of "
          f"{int(b.sum()) * DEN}/{DEN}, {int((vd == b * DEN).sum())} sites saturated", flush=True)
    # the same x in the exact four-set model
    codes = np.stack([quads[:, s] * n + quads[:, t] for s in range(4) for t in range(s + 1, 4)], axis=1)
    inv = np.searchsorted(pairs, codes)
    assert (pairs[inv] == codes).all()
    del codes
    q = np.minimum(DEN, X[inv].sum(axis=1))
    lid = np.full(len(pairs), -1, dtype=np.int64)
    lid[L] = np.arange(R)
    kill = np.zeros(R, dtype=np.int64)
    for s in range(6):
        r = lid[inv[:, s]]
        mk = r >= 0
        np.add.at(kill, r[mk], q[mk])
    de = np.maximum(ex * DEN - kill, 0)
    print(f"four-set model at the same x: {int((de == 0).sum())} of {R} rows met; {int((de > 0).sum())} short, "
          f"total shortfall {int(de.sum())}/{DEN} of total excess {int(ex.sum())}", flush=True)
    print(f"Answer: the cap-{CAP} union-bound LP is feasible, so no LK19-type Farkas certificate rules out "
          f"Δ(H) <= {CAP}; cap {CAP} stays open", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
