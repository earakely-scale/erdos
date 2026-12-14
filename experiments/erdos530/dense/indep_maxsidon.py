#!/usr/bin/env python3
"""Independent exact maximum Sidon subsets for the dense-extraction table (Erdős #530).

For every row of results_small.csv with m <= 73 (53 rows), regenerate D ⊆ Z_m with the
committed families.py (run as a subprocess, input only), compute F(D) = the largest Sidon
subset of D in Z_m with its own exact search, and compare with the CSV column `best`.
It does not use maxsidon.c, run.py or check_small.py.  Python standard library only.

Sidon in Z_m: all k(k-1) directed differences (a - b) mod m, a != b in S, are distinct.  This
also rules out 2a = 2b, since then a - b and b - a coincide.

Search (`max_sidon`).  Depth-first over the elements of D in increasing order.  A node keeps
the chosen set S, the bitmask U of the differences S uses, and the list C of later elements y
of D that are still *compatible* with S: the 2|S| differences ±(y - s), s in S, are pairwise
distinct and avoid U.  Choosing x from C refilters the rest of C against S + x from scratch.
A node is cut when |S| + |C| <= best so far, or when |S| has reached the largest k with
k(k - 1) <= m - 1 (a Sidon k-set uses k(k - 1) distinct nonzero residues).  Both cuts only
drop nodes whose subtree cannot beat the incumbent, so the search returns an exact maximum.
Every witness is re-checked from scratch (inside D, Sidon in Z_m).  As an internal
cross-check, each row is searched a second time with D in decreasing order (a different search
tree), and the two maxima must agree; the `sec` column covers both searches.
"""
import argparse
import csv
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
MMAX = 73


def is_sidon_mod(S, m):
    """all k(k-1) directed differences distinct (from scratch)"""
    ds = [(a - b) % m for a in S for b in S if a != b]
    return len(ds) == len(set(ds))


def diff_mask(y, S, m):
    """mask of the 2|S| differences ±(y - s) mod m, or None if they are not pairwise distinct"""
    mask = 0
    for s in S:
        for d in ((y - s) % m, (s - y) % m):
            bit = 1 << d
            if mask & bit:
                return None
            mask |= bit
    return mask


def max_sidon(D, m, reverse=False):
    """exact maximum Sidon subset of D in Z_m; returns (size, witness, nodes).
    reverse=True scans D in decreasing order (a different search tree, same maximum)."""
    kmax = 1
    while (kmax + 1) * kmax <= m - 1:
        kmax += 1
    best = [0, []]
    nodes = [0]

    def rec(S, U, C):
        nodes[0] += 1
        if len(S) > best[0]:
            best[0], best[1] = len(S), list(S)
        if len(S) >= kmax or len(S) + len(C) <= best[0]:
            return
        for i, x in enumerate(C):
            if len(S) + len(C) - i <= best[0]:
                return
            nx = diff_mask(x, S, m)          # compatible with S, so not None and disjoint from U
            S.append(x)
            U2 = U | nx
            C2 = []
            for y in C[i + 1:]:
                my = diff_mask(y, S, m)
                if my is not None and not (my & U2):
                    C2.append(y)
            rec(S, U2, C2)
            S.pop()

    rec([], 0, sorted(D, reverse=reverse))
    return best[0], best[1], nodes[0]


def load_instances(ms):
    out = subprocess.run([sys.executable, "-I", str(HERE / "families.py"), *map(str, ms)],
                         capture_output=True, text=True, check=True).stdout
    inst = {}
    for line in out.splitlines():
        f = line.split()
        if not f:
            continue
        name, m, k = f[0], int(f[1]), int(f[2])
        D = list(map(int, f[3:]))
        assert len(D) == k == len(set(D)) and all(0 <= d < m for d in D)
        inst[(name, m)] = D
    return inst


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O / PYTHONOPTIMIZE)")
    t0 = time.time()
    with open(HERE / "results_small.csv", newline="") as fh:
        rows = [r for r in csv.DictReader(fh) if int(r["m"]) <= MMAX]
    ms = sorted({int(r["m"]) for r in rows})
    inst = load_instances(ms)
    print("rows with m <= %d: %d; moduli %s" % (MMAX, len(rows), ms))
    print("%-16s %3s %4s %4s %4s %8s %7s" % ("family", "m", "|D|", "F", "csv", "nodes", "sec"))
    agree = 0
    for r in rows:
        name, m = r["family"], int(r["m"])
        D = inst[(name, m)]
        assert len(D) == int(r["size_D"]), (name, m, "size_D")
        t1 = time.time()
        F, S, nodes = max_sidon(D, m)
        assert len(S) == F and set(S) <= set(D) and is_sidon_mod(S, m), (name, m)
        F2, S2, _ = max_sidon(D, m, reverse=True)
        assert len(S2) == F2 and set(S2) <= set(D) and is_sidon_mod(S2, m), (name, m)
        assert F2 == F, (name, m, "forward and reverse searches differ")
        csv_best = int(r["best"])
        ok = F == csv_best
        agree += ok
        print("%-16s %3d %4d %4d %4d %8d %7.2f %s  witness %s" % (
            name, m, len(D), F, csv_best, nodes, time.time() - t1, "ok" if ok else "DIFFER",
            " ".join(map(str, S))), flush=True)
    print("total %.1f s" % (time.time() - t0))
    print("agree %d/%d" % (agree, len(rows)))
    return 0 if agree == len(rows) else 1


if __name__ == "__main__":
    sys.exit(main())
