"""MOBTERM_LK18: no H ⊇ G[X] built from admissible edges (G[X] plus heavy pairs) on the k = 11 Möbius core has
max degree <= 9 and every pair load < T4(10) = 1600.
Run python3 -IB mobterm_lk18.py   (verification only; reads mobterm_lk18_cert.txt)
    MOBTERM_LK18_SOLVE=1 python3 -IB mobterm_lk18.py   (regenerates the certificate with SciPy/HiGHS; not needed to check)

Imports mobterm, mobterm_lk15 (and through it mobterm_lk, mobterm_lk3, mobterm_lk8) unchanged.

Part K: every pair of X carrying a relation key (sum 0 or 5, difference 1 or D) is already a G[X] edge.
Part A: rebuild, in exact int64 arithmetic, the covering system of MOBTERM_LK18 §3 on LK8's pool of
  G[X]-edge-free four-sets through the 5,490 heavy pairs: one row per loaded pair p (load >= T4 after G[X]),
  one column per admissible extra edge e (heavy pair not in G[X]),
      A[p,e] = min(c(p,e), ex(p)) for e != p,  A[p,p] = ex(p),  ex(p) = load(p) - (T4 - 1),
  where c(p,e) is the number of pool four-sets containing both p and e.
  Any admissible H with no loaded pair and max degree <= 9 gives x in {0,1}^V with A x >= ex and
  sum_{e ∋ v} x_e <= 9 - deg_G(v).
Part C: read integer multipliers y_p >= 0 (rows) and z_v >= 0 (sites) and check exactly
      sum_p y_p ex(p) - sum_v z_v cap(v) - sum_e max(0, (A^T y)_e - z_a - z_b) > 0,
  which no x in [0,1]^V can satisfy together with the two systems (Farkas), so no such H exists.
"""
import os
import resource
import sys
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))   # python3 -I leaves the script folder off sys.path
import numpy as np

import mobterm
import mobterm_lk15

CERT = HERE / "mobterm_lk18_cert.txt"
SCALE = 1000


def part_k(sites, D, E):
    X = set(sites)
    keyed = set()
    for a in sites:
        for b in (-a, 5 - a, a + 1, a + D):
            if b in X and b != a:
                keyed.add(frozenset((a, b)))
    assert all(mobterm.relation(*sorted(p), 5, D) for p in keyed)
    assert keyed <= E
    print(f"Part K: {len(keyed)} pairs of X carry a relation key (sum 0/5, difference 1/D={D}); "
          f"all lie in G[X] ({len(E)} edges)", flush=True)


def part_a(sites, E, T4, cand_v):
    n = len(sites)
    T1 = mobterm.thresholds(mobterm_lk15.L, "final")[0]
    cand, npool, quads = mobterm_lk15.build_pool(sites, E, cand_v)
    quads = np.sort(quads, axis=1)
    cc = np.sort(np.array(cand, dtype=np.int64), axis=1)
    ccode = cc[:, 0] * n + cc[:, 1]
    assert len(set(ccode.tolist())) == len(cand)
    idx = {v: i for i, v in enumerate(sites)}
    Ecode = {min(idx[a], idx[b]) * n + max(idx[a], idx[b]) for a, b in (tuple(e) for e in E)}
    inG = np.array([c in Ecode for c in ccode.tolist()])
    codes = np.stack([quads[:, x] * n + quads[:, y] for x in range(4) for y in range(x + 1, 4)], axis=1)
    srt = np.argsort(ccode)
    sc = ccode[srt]
    pos = np.minimum(np.searchsorted(sc, codes), len(sc) - 1)
    hit = sc[pos] == codes
    cid = np.full(codes.shape, -1, dtype=np.int64)
    cid[hit] = srt[pos[hit]]
    assert hit.any(axis=1).all()            # every pool four-set passes through a heavy pair
    assert not inG[cid[hit]].any()          # pool four-sets are G[X]-edge-free
    load = np.bincount(cid[hit], minlength=len(cand))
    loaded = np.where((load >= T4) & ~inG)[0]
    ex_all = load - (T4 - 1)
    var = np.where(~inG)[0]
    vid = np.full(len(cand), -1, dtype=np.int64)
    vid[var] = np.arange(len(var))
    rid = np.full(len(cand), -1, dtype=np.int64)
    rid[loaded] = np.arange(len(loaded))
    keys = []
    for a in range(6):
        for b in range(6):
            if a == b:
                continue
            m = (cid[:, a] >= 0) & (cid[:, b] >= 0)
            pa, eb = cid[m, a], cid[m, b]
            k = (rid[pa] >= 0) & (vid[eb] >= 0)
            keys.append(rid[pa[k]] * len(var) + vid[eb[k]])
    keys = np.concatenate(keys)
    uk, cnt = np.unique(keys, return_counts=True)
    r, c = uk // len(var), uk % len(var)
    ex = ex_all[loaded]
    val = np.minimum(cnt, ex[r])
    # diagonal: A[p,p] = ex(p) (a loaded pair never meets itself in a four-set's other five pairs)
    assert not np.any(c == vid[loaded][r])
    r = np.r_[r, np.arange(len(loaded))]
    c = np.r_[c, vid[loaded]]
    val = np.r_[val, ex]
    degG = Counter(v for e in E for v in e)
    cap = np.array([T1 - 1 - degG[v] for v in sites], dtype=np.int64)
    assert cap.min() >= 0
    print(f"Part A: pool {npool} four-sets; {len(cand)} heavy pairs, {int(inG.sum())} of them in G[X], "
          f"{len(var)} admissible extra edges; {len(loaded)} loaded pairs after G[X], total excess "
          f"{int(ex.sum())}; matrix {len(loaded)} x {len(var)} with {len(val)} nonzeros; site capacities "
          f"9 - deg_G(v) in [{int(cap.min())}, {int(cap.max())}]", flush=True)
    return dict(n=n, r=r, c=c, val=val, ex=ex, cap=cap, vc=cc[var], loaded=cc[loaded], P=len(loaded), V=len(var))


def solve(sites, S):
    import scipy.sparse as sp
    from scipy.optimize import linprog
    P, V, n = S["P"], S["V"], S["n"]
    A = sp.csr_matrix((S["val"].astype(float), (S["r"], S["c"])), shape=(P, V))
    vc = S["vc"]
    Dm = sp.csr_matrix((np.ones(2 * V), (np.r_[vc[:, 0], vc[:, 1]], np.r_[np.arange(V), np.arange(V)])), shape=(n, V))
    cost = np.r_[-S["ex"].astype(float), S["cap"].astype(float), np.ones(V)]
    Aub = sp.hstack([A.T, -Dm.T, -sp.identity(V)]).tocsr()
    res = linprog(cost, A_ub=Aub, b_ub=np.zeros(V), bounds=[(0, 1)] * P + [(0, None)] * (n + V), method="highs")
    assert res.status == 0 and -res.fun > 0, res.message
    y = np.round(res.x[:P] * SCALE).astype(np.int64)
    z = np.round(res.x[P:P + n] * SCALE).astype(np.int64)
    lines = [f"y {sites[a]} {sites[b]} {int(w)}" for (a, b), w in zip(S["loaded"], y) if w > 0]
    lines += [f"z {sites[v]} {int(w)}" for v, w in enumerate(z) if w > 0]
    CERT.write_text("\n".join(lines) + "\n")
    print(f"LP optimum {-res.fun:.3f}; wrote {CERT.name} ({len(lines)} lines)")


def part_c(sites, S):
    idx = {v: i for i, v in enumerate(sites)}
    n, P, V = S["n"], S["P"], S["V"]
    rowof = {(int(a), int(b)): k for k, (a, b) in enumerate(S["loaded"])}
    y = np.zeros(P, dtype=np.int64)
    z = np.zeros(n, dtype=np.int64)
    ny = nz = 0
    for line in CERT.read_text().splitlines():
        f = line.split()
        if f[0] == "y":
            a, b = sorted((idx[int(f[1])], idx[int(f[2])]))
            k = rowof[(a, b)]
            assert y[k] == 0 and int(f[3]) > 0
            y[k] = int(f[3]); ny += 1
        else:
            assert f[0] == "z" and len(f) == 3
            v = idx[int(f[1])]
            assert z[v] == 0 and int(f[2]) > 0
            z[v] = int(f[2]); nz += 1
    assert (y >= 0).all() and (z >= 0).all()
    assert int(np.abs(S["val"]).max()) * int(y.max()) * len(S["val"]) < 2**62   # no int64 overflow
    g = np.zeros(V, dtype=np.int64)
    np.add.at(g, S["c"], S["val"] * y[S["r"]])
    vc = S["vc"]
    g -= z[vc[:, 0]] + z[vc[:, 1]]
    lhs = int(S["ex"] @ y)
    capz = int(S["cap"] @ z)
    pos = int(np.maximum(g, 0).sum())
    margin = lhs - capz - pos
    assert margin > 0
    print(f"Part C: certificate {CERT.name}: {ny} row multipliers y_p, {nz} site multipliers z_v (scale "
          f"{SCALE}); sum y·ex = {lhs}, sum z·cap = {capz}, sum_e max(0, (A^T y)_e - z_a - z_b) = {pos}; "
          f"margin {margin} > 0, so A x >= ex, deg constraints and 0 <= x <= 1 are infeasible", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    start = time.time()
    sites, D, E, T4, cand_v = mobterm_lk15.setup()
    part_k(sites, D, E)
    S = part_a(sites, E, T4, cand_v)
    if os.environ.get("MOBTERM_LK18_SOLVE") == "1":   # not argv: mobterm_lk4 parses sys.argv on import
        solve(sites, S)
    part_c(sites, S)
    print("Answer (a): no H with G[X] ⊆ H ⊆ G[X] ∪ {heavy pairs} has max degree <= 9 and no loaded pair at L = 10",
          flush=True)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"time {time.time() - start:.0f} s, peak RSS {rss} KiB", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
