"""Exact number of cycle clauses left in one cube of the full encoding (NOTES §5(a)).

A cube fixes the colours of the star edges {0, j}: colour 0 for 1 <= j <= d0, colour 1 for
the next d1, colour 2 for the last d2 (d0 + d1 + d2 = m - 1). The full encoding has one
clause "not all n edges of C have colour c" per n-cycle C of K_m and colour c. The fixed
star satisfies such a clause when C passes through vertex 0 and one of its two star edges
has a colour other than c. So:
  - a cycle avoiding vertex 0 keeps all 3 clauses;
  - a cycle through 0 whose two star edges lie in the same block i keeps 1 clause (c = i);
  - a cycle through 0 whose two star edges lie in different blocks keeps none.
Left = 3 (m-1)_n / (2n) + (m-3)_(n-3) * sum_i C(d_i, 2), with falling factorials (x)_k.

Usage: python3 -B clause_count.py   (stdlib only; prints the checks and exits 0 if all pass)
"""
import itertools
import math
import sys


def falling(x, k):
    return math.perm(x, k) if 0 <= k <= x else 0


def left(n, m, prof):
    return 3 * falling(m - 1, n) // (2 * n) + falling(m - 3, n - 3) * sum(math.comb(d, 2) for d in prof)


def total(n, m):
    return 3 * falling(m, n) // (2 * n)


def brute(n, m, prof):
    """Count the clauses the fixed star does not satisfy, cycle by cycle."""
    star = {}
    j = 1
    for c, d in enumerate(prof):
        for _ in range(d):
            star[j] = c
            j += 1
    assert j == m
    kept = 0
    for verts in itertools.combinations(range(m), n):
        first, rest = verts[0], verts[1:]
        for perm in itertools.permutations(rest):
            if perm[0] > perm[-1]:  # each cycle once: fix the first vertex and a direction
                continue
            cyc = (first,) + perm
            for c in range(3):
                ok = True
                for a, b in zip(cyc, cyc[1:] + cyc[:1]):
                    if 0 in (a, b) and star[a + b] != c:
                        ok = False  # a star edge of another colour satisfies the clause
                        break
                kept += ok
    return kept


def profiles(m):
    return [(d0, d1, m - 1 - d0 - d1) for d0 in range(m) for d1 in range(d0 + 1)
            if 0 <= m - 1 - d0 - d1 <= d1]


def main():
    ok = True
    # 1. The formula against a cycle-by-cycle count, every cube of a few small cases.
    for n, m in [(4, 6), (4, 8), (5, 8), (6, 8)]:
        good = all(brute(n, m, p) == left(n, m, p) for p in profiles(m))
        ok &= good
        print(f"brute force n={n} m={m}: formula matches on all {len(profiles(m))} cubes: {good}")
    # 2. The two C8/K16 logs of full_cube.sh (first line: "N cycle clauses appended").
    for p, logged in [((5, 5, 5), 53281800), ((15, 0, 0), 64864800)]:
        f = left(8, 16, p)
        ok &= f == logged
        print(f"n=8 m=16 cube {p}: formula {f:,}, log {logged:,}, equal: {f == logged}")
    # 3. Extremes over all cubes for n = 7 (m = 25) and n = 9 (m = 33).
    for n, m in [(7, 25), (9, 33)]:
        vals = sorted((left(n, m, p), p) for p in profiles(m))
        (lo, plo), (hi, phi) = vals[0], vals[-1]
        t = total(n, m)
        print(f"n={n} m={m}: {len(vals)} cubes; full encoding {t:,} clauses; left per cube: "
              f"min {lo:,} at {plo} ({lo / t:.4f}), max {hi:,} at {phi} ({hi / t:.4f}); "
              f"sum over all cubes {sum(v for v, _ in vals):,}")
    print("ALL CHECKS PASS" if ok else "MISMATCH")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
