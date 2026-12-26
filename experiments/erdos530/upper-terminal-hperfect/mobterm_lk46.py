"""MOBTERM_LK46 (Erdős #530, BOUND P9ck, t-1207a4d630): tau_nhp(H') >= TAU for the 138-edge covers S138 and S138P.

Input: mobterm_lk46.json (found by a search that is not part of this check, MOBTERM_LK46.md section 4).  Per cover:
  witnesses  vertex sets U, as base64 bitmasks over sorted(X) (bit i = i-th site, little-endian);
  cuts       lists of row numbers: rows 0..n-1 are the witnesses, later rows are the cuts in order;
  branch     the search branches on the first `branch` witnesses only;
  weights    [row, y] pairs, y a positive integer, for the top of the search;
  local      one list of such pairs for each subproblem with two sites chosen, in the order the search finds them.
Checks, for each cover H' = mobterm_lk17.host(...):
  A. every H'[U] is exactly a K4 subdivision with four odd faces of length >= 5, and ep3.certify gives x >= 0 with all
     edge and odd-hole inequalities and w.x > alpha_w (mobterm_lk31.k4_certified, exact); LK39's T18 meets every U;
  B. the cuts are derived in integers: a sum of earlier rows a.x >= b, halved and rounded up (Chvatal-Gomory), with
     coefficients capped at the right-hand side.  They hold for every hitting set;
  C. no (TAU - 1)-set hits the family: a complete branch and bound (`no_cover`, `refute`), pruned by the weighted rows.
No solver is used anywhere in this check.  Arithmetic is exact: Fractions, Python ints, numpy integers, and float32
products of non-negative integers whose sums are asserted to stay below 2^24.
Imported modules are unchanged.  Run: python3 -IB mobterm_lk46.py > mobterm_lk46.log (timing on stderr).
"""
import base64
import hashlib
import itertools
import io
import json
import os
import resource
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "terminal-census")]

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_v, "1")            # one process per cover, one thread each

import numpy as np            # noqa: E402
import mobterm_lk17 as lk17   # noqa: E402
import mobterm_lk31 as lk31   # noqa: E402
import mobterm_lk39 as lk39   # noqa: E402

TAU = {"S138": 12, "S138P": 12}
UNIT = 10 ** 6
DATA = "mobterm_lk46.json"
DATA_SHA = "aa466084e827583601ab22353d59c565fe9487f1a75b9452bf5cf541ab9b9a43"


def derive(F, cuts):
    """Rows a.x >= b valid for the 0/1 vector x of every hitting set.  F: witness x class incidence (0/1)."""
    A, b = [r.astype(np.int64) for r in F], [1] * len(F)
    for ids in cuts:
        assert len(set(ids)) == len(ids) and all(0 <= i < len(A) for i in ids)
        rhs = (sum(b[i] for i in ids) + 1) // 2
        A.append(np.minimum((sum(A[i] for i in ids) + 1) // 2, rhs))
        b.append(rhs)
    return A, b


def refute(F, A, b, y, k, batch=2048, stop=-1):
    """(True iff no k columns of F hit every row, number of search nodes, front).  Exact and complete.

    A x >= b: valid rows; y > 0: integer weights with y.A <= UNIT on every column (asserted).  If the chosen columns C
    leave rhs b' = b - A[:, C], then j more columns can only finish if sum_c y_c max(b'_c, 0) <= j * UNIT.
    Nodes are processed in batches: k columns left, rows still unhit, columns still allowed, b', and that sum.
    With stop >= 0, nodes with `stop` columns left are not searched but returned in front, as (chosen, allowed)."""
    n, m = F.shape
    F = F.astype(bool)
    if not len(A):                                  # no weighted row: use "at least one more column"
        A, b, y = np.ones((1, m), int), np.ones(1, int), np.ones(1, int)
    Ff = F.astype(np.float32)
    assert (y > 0).all() and (A >= 0).all() and (b >= 0).all() and max(n, m) < 2 ** 24
    assert (y @ A).max() <= UNIT < 2 ** 24          # so every float32 sum below is an exact integer
    lev = [(c, t) for c in range(len(A)) for t in range(1, max(int(A[c].max()), 1) + 1)]
    lc, lt = (np.array(z) for z in zip(*lev))
    D = np.array([y[c] * (A[c] >= t) for c, t in lev], dtype=np.float32)
    AT = A.T.astype(np.int32)
    nodes, front = 1, []
    stack = [(k, np.ones((1, n), bool), np.ones((1, m), bool), b.astype(np.int32)[None], np.array([int(y @ b)]),
              np.zeros((1, 0), int))]
    while stack:
        k, *Z = stack.pop()
        if len(Z[0]) > batch:
            stack.append((k, *(z[batch:] for z in Z)))
            Z = [z[:batch] for z in Z]
        rem, al, nd, tw, ch = Z
        if not rem.any(1).all():
            return False, nodes, front                     # some node has hit every row
        s = tw <= k * UNIT
        if k == 0 or not s.any():
            continue
        rem, al, nd, tw, ch = (z[s] for z in (rem, al, nd, tw, ch))
        # drop[i, q] = sum_c y_c min(A[c, q], max(b'_c, 0)): how much the sum falls if column q is chosen
        drop = ((nd[:, lc] >= lt).astype(np.float32) @ D).astype(np.int64)
        al = al & (tw[:, None] - drop <= (k - 1) * UNIT)        # the others fail the bound right after being chosen
        cnt = al.astype(np.float32) @ Ff.T
        cnt[~rem] = 1e9
        j = cnt.argmin(1)                           # an unhit row with fewest allowed columns; 0 of them: dead end
        s = cnt[np.arange(len(j)), j] > 0
        if not s.any():
            continue
        rem, al, nd, tw, ch, drop, j = (z[s] for z in (rem, al, nd, tw, ch, drop, j))
        if k == stop:
            front += list(zip(ch, al))
            continue
        cand = al & F[j]
        key = np.where(cand, -(rem.astype(np.float32) @ Ff), 1e9)
        rank = np.empty(key.shape, np.int32)
        np.put_along_axis(rank, np.argsort(key, 1, kind="stable"), np.arange(m, dtype=np.int32)[None], 1)
        i, q = np.nonzero(cand)                     # child: choose q, and forbid the candidates tried before q
        nodes += len(i)
        stack.append((k - 1, rem[i] & ~F.T[q], al[i] & (~cand[i] | (rank[i] > rank[i, q][:, None])),
                      nd[i] - AT[q], tw[i] - drop[i, q], np.hstack([ch[i], q[:, None]])))
    return True, nodes, front


def pick(A, b, pairs):
    """The rows named in a weight list, with their integer weights."""
    ids = [i for i, _ in pairs]
    assert len(set(ids)) == len(ids) and all(type(v) is int and v > 0 for _, v in pairs)
    return np.array([A[i] for i in ids]), np.array([b[i] for i in ids]), np.array([v for _, v in pairs], dtype=np.int64)


def no_cover(F, A, b, top, local, k):
    """(True only if no k columns of F hit every row, nodes, subproblems).  local(j) is the weight list of the j-th
    subproblem: columns C chosen, |C| = 2, other columns restricted to the allowed ones.  There a row a.x >= b becomes
    a.x >= b - a(C) =: r on the allowed columns, coefficients capped at r; rows with r <= 0 say nothing."""
    ok, nodes, front = refute(F, *pick(A, b, top), k, stop=k - 2)
    for j, (C, al) in enumerate(front):
        A1, b1, y1 = pick(A, b, local(j))
        r = b1 - A1[:, C].sum(1)
        p = r > 0
        F1 = F[~F[:, C].astype(bool).any(1)][:, al]
        ok1, n1, _ = refute(F1, np.minimum(A1[p][:, al], r[p, None]), r[p], y1[p], k - 2)
        ok, nodes = ok and ok1, nodes + n1
    return ok, nodes, len(front)


def self_test():
    """derive and refute against brute force on small random families."""
    rng = np.random.default_rng(530)
    runs = 0
    for _ in range(150):
        n, m = int(rng.integers(3, 14)), int(rng.integers(3, 9))
        F = rng.random((n, m)) < rng.uniform(.15, .5)
        F[np.arange(n), rng.integers(0, m, n)] = True
        cuts = [rng.choice(n + c, 3, replace=False).tolist() for c in range(6)]
        A, b = (np.array(z) for z in derive(F, cuts))
        X = np.array(list(itertools.product((0, 1), repeat=m)))
        hits = (X @ F.T.astype(int) > 0).all(1)
        assert (X[hits] @ A.T >= b).all()
        h = int(X[hits].sum(1).min())
        y = rng.integers(1, 100, len(A))
        y = np.maximum(y * (UNIT // 2) // (y @ A).max(), 1)
        for k in range(m + 1):
            assert refute(F, A, b, y, k, batch=int(rng.integers(1, 9)))[0] == (k < h)
            runs += 1
            if k >= 2:
                w = [[i, int(v)] for i, v in enumerate(y)]
                assert no_cover(F, A, b, w, lambda j: rng.permutation(w)[:len(w) - j % 3].tolist(), k)[0] == (k < h)
                runs += 1
    print(f"self-test: derive, refute and no_cover agree with brute force on 150 random families ({runs} runs)")


def check(name, tau, rec, X, S, nb):
    sites = sorted(X)
    size = (len(sites) + 7) // 8
    fam = []
    for t in rec["witnesses"]:
        raw = base64.b64decode(t, validate=True)
        z = int.from_bytes(raw, "little")
        assert len(raw) == size and z >> len(sites) == 0
        fam.append(frozenset(v for i, v in enumerate(sites) if z >> i & 1))
    assert len(set(fam)) == len(fam)
    with_s = 0
    for U in fam:
        assert U <= X and lk31.k4_certified(U, nb) is True
        with_s += any(a in U and b in U for a, b in S)
    sz = sorted(map(len, fam))
    print(f"A. {len(fam)} induced odd-K4 subdivisions, each certified non-h-perfect on the full H'[U]; {with_s} "
          f"contain S' edges; sizes: min {sz[0]}, median {sz[len(sz) // 2]}, max {sz[-1]}")
    T18 = lk39.CERT[name][0]
    assert len(T18) == 18 and all(U & T18 for U in fam)
    print("   LK39's 18-set T (H'-T h-perfect) meets every witness, as it must")
    n_cls, maxi = lk31.maximal_classes(fam)
    F = np.array([[c >> j & 1 for c in maxi] for j in range(len(fam))])
    A, b = derive(F, rec["cuts"])
    A1, b1, y1 = pick(A, b, rec["weights"])
    tot = int(y1 @ b1)
    print(f"B. {n_cls} incidence classes, {len(maxi)} maximal; {len(rec['cuts'])} derived cuts; {len(y1)} weighted "
          f"rows, at most {UNIT} on every class, total {tot}: at least {-(-tot // UNIT)} sites without any search")
    ok, nodes, subs = no_cover(F[:rec["branch"]], A, b, rec["weights"], rec["local"].__getitem__, tau - 1)
    assert ok and subs == len(rec["local"])
    print(f"C. complete branch and bound: no {tau - 1}-set hits the family ({subs} subproblems with two sites chosen, "
          f"{nodes} nodes)")
    print(f"   => {tau} <= tau_nhp(H') <= 18 for {name}   [exact computation + paper proof; upper bound: LK39]")


def run(job):
    """One cover, in its own process; returns what it prints."""
    (name, fn, sha), rec, X, E, t0 = job
    out = io.StringIO()
    with redirect_stdout(out):
        S, nb = lk17.host(fn, sha, X, E)
        print(f"== {name}: H' = G[X] + S' ({fn}, SHA-256 ok): {len(X)} sites, {len(E) + len(S)} edges")
        check(name, TAU[name], rec, X, S, nb)
    print(f"   [{name} {time.time() - t0:.0f} s]", file=sys.stderr, flush=True)
    return out.getvalue()


def main():
    t0 = time.time()
    self_test()
    raw = (HERE / DATA).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == DATA_SHA
    data = json.loads(raw)
    _, X, E = lk17.base()
    assert [c[0] for c in lk17.COVERS] == list(TAU) == list(data)
    with ProcessPoolExecutor(2) as pool:
        for text in pool.map(run, [(c, data[c[0]], X, E, t0) for c in lk17.COVERS]):
            print(text, end="")
    print("ALL CHECKS PASSED")
    rss = max(resource.getrusage(w).ru_maxrss for w in (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(f"{time.time() - t0:.1f} s, peak RSS {rss} KiB per process", file=sys.stderr)


if __name__ == "__main__":
    main()
