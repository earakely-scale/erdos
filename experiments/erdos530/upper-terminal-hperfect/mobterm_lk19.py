"""MOBTERM_LK19: no no-loaded-pair H ⊇ G[X] with Δ(H) ≤ 4 on the k = 11 Möbius core (L = 10).
Run python3 -IB mobterm_lk19.py.

Imports mobterm_lk15 (and through it mobterm_lk8) unchanged.

Rebuilds LK15's pool of G[X]-edge-free additive four-sets through the 5,490 heavy pairs, forms the
union-bound covering system (one row per heavy non-edge p of load >= T4, excess ex_p = load_p - T4 + 1;
column e = any pair in the pool, coefficient A[p,e] = min(#pool four-sets through p containing e, ex_p),
A[p,p] = ex_p), and checks an integer Farkas certificate Y >= 0 (mobterm_lk19_Y4.txt, keyed by the pair's
two sites) and Z >= 0 (mobterm_lk19_Z4.txt, keyed by site): with b_v = 4 - deg_G(v) it asserts W_e = sum_p Y_p A[p,e] <= Z_u + Z_v on
every column with b_u, b_v > 0, and sum_p Y_p ex_p > sum_v b_v Z_v.  All arithmetic is integer.
"""
import resource
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
import numpy as np
import scipy.sparse as sp

import mobterm_lk15

CAP = 4
Y_FILE = HERE / "mobterm_lk19_Y4.txt"
Z_FILE = HERE / "mobterm_lk19_Z4.txt"


def system(sites, E, T4, cand, quads):
    n = len(sites)
    codes = np.stack([quads[:, x] * n + quads[:, y] for x in range(4) for y in range(x + 1, 4)], axis=1)
    pairs, inv = np.unique(codes, return_inverse=True)
    inv = inv.reshape(codes.shape)
    P = len(pairs)
    cv = np.array([i * n + j for i, j in cand], dtype=np.int64)
    cc = np.minimum(np.searchsorted(pairs, cv), P - 1)
    hit = pairs[cc] == cv
    iscand = np.zeros(P, dtype=bool)
    iscand[cc[hit]] = True
    load = np.bincount(inv.ravel(), minlength=P).astype(np.int64)
    ov = iscand & (load >= T4)
    L = np.where(ov)[0]
    lid = np.full(P, -1)
    lid[L] = np.arange(len(L))
    ex = (load[L] - T4 + 1).astype(np.int64)
    rows, cols = [], []
    for a in range(6):
        msk = ov[inv[:, a]]
        for c in range(6):
            if a != c:
                rows.append(lid[inv[msk, a]])
                cols.append(inv[msk, c])
    rows, cols = np.concatenate(rows), np.concatenate(cols)
    C = sp.coo_matrix((np.ones(len(rows), np.int64), (rows, cols)), shape=(len(L), P)).tocsr()
    C.sum_duplicates()
    C.data = np.minimum(C.data, np.repeat(ex, np.diff(C.indptr)))
    A = (C + sp.csr_matrix((ex, (np.arange(len(L)), L)), shape=C.shape)).tocsr()
    return pairs, L, ex, A, int(iscand.sum()), int((load[iscand]).max())


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    sites, D, E, T4, cand_v = mobterm_lk15.setup()
    n = len(sites)
    idx = {v: i for i, v in enumerate(sites)}
    cand, npool, quads = mobterm_lk15.build_pool(sites, E, cand_v)
    assert all(i < j for i, j in cand)
    pairs, L, ex, A, ncand, maxload = system(sites, E, T4, cand, quads)
    del quads
    R = len(L)
    print(f"pool: {npool} G[X]-edge-free four-sets, {len(pairs)} pairs in them; {ncand} heavy non-edges in the "
          f"pool, {R} with load >= T4={T4} (max {maxload}), total excess {int(ex.sum())}; A has {A.nnz} "
          f"nonzeros", flush=True)
    deg = Counter(v for e in E for v in e)
    degi = np.array([deg[v] for v in sites], dtype=np.int64)
    b = np.maximum(CAP - degi, 0)
    assert degi.max() == 4
    pi, pj = pairs // n, pairs % n
    okc = (b[pi] > 0) & (b[pj] > 0)
    # certificate
    Yd = {}
    for line in Y_FILE.read_text().splitlines():
        a, c, y = map(int, line.split())
        Yd[(idx[a], idx[c])] = y
    Y = np.zeros(R, dtype=np.int64)
    for r, p in enumerate(L):
        Y[r] = Yd.pop((int(pi[p]), int(pj[p])), 0)
    assert not Yd and (Y >= 0).all()
    W = A.T.tocsr() @ Y
    assert int(np.abs(A.data).max()) * int(Y.sum()) < 2 ** 62   # no int64 overflow in W
    W[~okc] = 0
    Z = np.zeros(n, dtype=np.int64)
    for line in Z_FILE.read_text().splitlines():
        v, z = map(int, line.split())
        Z[idx[v]] = z
    assert (W <= Z[pi] + Z[pj]).all() and (Z >= 0).all()
    lhs = sum(int(e) * int(y) for e, y in zip(ex, Y))
    rhs = sum(int(c) * int(z) for c, z in zip(b, Z))
    assert lhs > rhs
    print(f"certificate (cap {CAP}): {int((Y > 0).sum())} rows with Y>0, sum Y_p ex_p = {lhs} > "
          f"sum_v b_v Z_v = {rhs} (margin {lhs - rhs}); W_e <= Z_u + Z_v on all {int(okc.sum())} pool pairs "
          f"with both ends of G-degree < {CAP}", flush=True)
    print(f"Answer: no H ⊇ G[X] with max degree <= {CAP} has every heavy-pair load < T4; with LK15's cap-6 H, "
          f"the minimum max degree is 5 or 6", flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
