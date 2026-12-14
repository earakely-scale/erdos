#!/usr/bin/env python3
"""Independent check of the height <= 1 claims in README.md (Erdős #105, gap 5).

Written from the README's definitions only: it does not import or call search.c or any other
script of this folder.  It reads the FOUND lines of logs/h1_10_6.log and
logs/control_h2_10_6.log as input for the closure test, and those of logs/h1_9_6_nosym.log and
logs/h1_10_6.log only to compare them with its own results.  Python standard library only, exact
integer arithmetic throughout (homogeneous coordinates in the real projective plane).

Definitions (README "Setting").  A point is an integer triple (x, y, z) != 0 with gcd 1, scaled so
that its first nonzero coordinate is positive; z = 0 points are directions.  For a finite set A,
lines(A) is the set of lines through two points of A.  A is *valid for NA/NB* when |A| = NA, A is
not collinear, and some set B of at most NB points, disjoint from A, meets every line of A.

Exact minimum cover.  A point of B lies either on >= 2 lines of A (then it is the intersection of
two of them, and it is not in A), or on exactly one line ("private" point; every line has
infinitely many of those).  So min|B| is the minimum number of sets, chosen from
  { lines through X : X = l ∩ m, l != m in lines(A), X not in A }  and  { {l} : l in lines(A) },
that cover lines(A).  Here min|B| is computed exactly by branch and bound: branch on the uncovered
line with the fewest candidate points; use a private point only on a line with no intersection
candidate (otherwise any intersection point on that line covers a superset); bound by
ceil(#uncovered / max coverage of one candidate).  For each set found with min|B| <= NB the
script also builds an explicit B (private points made concrete) and re-checks it from scratch.
"""
import argparse
import itertools
import sys
import time
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent


# ---------------------------------------------------------------- projective geometry (exact)
def norm(v):
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    if g == 0:
        raise ValueError("zero vector")
    v = tuple(c // g for c in v)
    for c in v:
        if c:
            return v if c > 0 else tuple(-x for x in v)


def cross(a, b):
    return norm((a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]))


def incident(line, p):
    return line[0] * p[0] + line[1] * p[1] + line[2] * p[2] == 0


def pool_height(h):
    pts = set()
    for v in itertools.product(range(-h, h + 1), repeat=3):
        if v != (0, 0, 0):
            pts.add(norm(v))
    return sorted(pts)


def lines_of(A):
    return sorted({cross(p, q) for p, q in itertools.combinations(A, 2)})


# ---------------------------------------------------------------- exact minimum cover
def cover_instance(A):
    """lines of A and, for every intersection point X of two lines of A with X not in A,
    the bitmask of the lines of A through X."""
    Aset = set(A)
    L = lines_of(A)
    pts = {}
    for l, m in itertools.combinations(L, 2):
        X = cross(l, m)
        if X not in Aset and X not in pts:
            pts[X] = sum(1 << i for i, ln in enumerate(L) if incident(ln, X))
    return L, pts


def min_cover(L, pts, cap):
    """Exact minimum number of points covering all lines, if it is <= cap; else None.
    Returns (size, chosen) with chosen a list of intersection points or ('private', i)."""
    n = len(L)
    full = (1 << n) - 1
    cand = list(pts.items())
    on_line = [[(X, m) for X, m in cand if m >> i & 1] for i in range(n)]

    def rec(unc, chosen, budget):
        if unc == 0:
            return list(chosen)
        if budget == 0:
            return None
        # lower bound: ceil(|unc| / max coverage)
        mc = 1
        for _, m in cand:
            c = bin(m & unc).count("1")
            if c > mc:
                mc = c
        if -(-bin(unc).count("1") // mc) > budget:
            return None
        # branch on the uncovered line with fewest candidates
        bi, bc = -1, None
        u = unc
        while u:
            low = u & -u
            i = low.bit_length() - 1
            u ^= low
            k = len(on_line[i])
            if bc is None or k < bc:
                bi, bc = i, k
                if k == 0:
                    break
        if bc == 0:
            chosen.append(("private", bi))
            r = rec(unc & ~(1 << bi), chosen, budget - 1)
            chosen.pop()
            return r
        for X, m in on_line[bi]:
            chosen.append(X)
            r = rec(unc & ~m, chosen, budget - 1)
            chosen.pop()
            if r is not None:
                return r
        return None

    # iterative deepening gives the exact minimum
    for b in range(0, cap + 1):
        r = rec(full, [], b)
        if r is not None:
            return (b, r)
    return None


def naive_le(L, pts, cap):
    """Second, simpler decision procedure (option --naive): is there a cover with <= cap points?
    Branch on the lowest uncovered line; try every intersection point on it AND a private
    point; no bound, no dominance rule."""
    masks = list(pts.values())

    def ok(unc, b):
        if unc == 0:
            return True
        if b == 0:
            return False
        low = unc & -unc
        for m in masks:
            if m & low and ok(unc & ~m, b - 1):
                return True
        return ok(unc & ~low, b - 1)

    return ok((1 << len(L)) - 1, cap)


def concrete_B(A, L, chosen):
    """turn the chosen cover into explicit points (private points made concrete)."""
    Aset = set(A)
    B = [c for c in chosen if not isinstance(c, tuple) or c[0] != "private"]
    for c in chosen:
        if isinstance(c, tuple) and c[0] == "private":
            l = L[c[1]]
            # two independent points on l
            basis = [norm(cross(l, e)) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)) if any(cross_raw(l, e))]
            P, Q = basis[0], next(q for q in basis[1:] if any(cross_raw(P, q)))
            t = 0
            while True:
                X = norm(tuple(P[j] + t * Q[j] for j in range(3)))
                others = [m for m in L if m != l and incident(m, X)]
                if X not in Aset and X not in B and not others:
                    B.append(X)
                    break
                t += 1
    return B


def cross_raw(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def check_B(A, B, nb):
    """from-scratch check of the #105 conditions for (A, B)."""
    assert len(set(B)) == len(B) <= nb
    assert not set(A) & set(B)
    assert len(lines_of(A)) > 1  # A not collinear
    for p, q in itertools.combinations(A, 2):
        l = cross(p, q)
        assert any(incident(l, b) for b in B), (p, q)
    return True


# ---------------------------------------------------------------- symmetry (24 signed permutations)
def group():
    maps = set()
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((1, -1), repeat=3):
            maps.add((perm, signs))
    return sorted(maps)


def apply(g, p):
    perm, signs = g
    return norm(tuple(signs[j] * p[perm[j]] for j in range(3)))


def image(g, S):
    return frozenset(apply(g, p) for p in S)


def orbits(sets):
    G = group()
    seen, out = set(), []
    for S in sorted(sets, key=lambda s: sorted(s)):
        if S in seen:
            continue
        orb = {image(g, S) for g in G}
        out.append(orb)
        seen |= orb
    return out


# ---------------------------------------------------------------- main
def parse_all_found(path):
    out = []
    for line in path.read_text().splitlines():
        if line.startswith("FOUND:"):
            pts = []
            for tok in line.split()[1:]:
                pts.append(norm(tuple(int(c) for c in tok.strip("()").split(","))))
            out.append(pts)
    return out


def parse_found(path):
    found = parse_all_found(path)
    if not found:
        raise SystemExit(f"no FOUND line in {path}")
    return found[0]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--naive", action="store_true",
                    help="also decide every pool case with the unbounded solver naive_le and "
                         "compare the valid sets exactly (adds about 30 s)")
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError("run with assertions enabled (no -O / PYTHONOPTIMIZE)")
    t0 = time.time()

    P = pool_height(1)
    print("pool height<=1:", len(P), "points")
    print(" ", " ".join("(%d,%d,%d)" % p for p in P))
    assert len(P) == 13

    # every subset of size 8..13: exact min|B| up to cap 8 (the largest NB asked for)
    sizes = {8: [3], 9: [4, 6], 10: [5, 6], 11: [6], 12: [7], 13: [8]}
    capmax = 8
    minb = {}
    for na in sorted(sizes):
        hist = {}
        for A in itertools.combinations(P, na):
            L, pts = cover_instance(A)
            assert len(L) > 1  # no 8 of these 13 points are collinear
            r = min_cover(L, pts, capmax)
            minb[A] = r
            key = r[0] if r else ">%d" % capmax
            hist[key] = hist.get(key, 0) + 1
        print("NA %2d: %4d subsets, min|B| histogram %s" % (
            na, sum(hist.values()), dict(sorted(hist.items(), key=lambda kv: str(kv[0]).zfill(4)))))

    results = {}
    for na in sorted(sizes):
        for nb in sizes[na]:
            valid = []
            for A, r in minb.items():
                if len(A) == na and r is not None and r[0] <= nb:
                    L = lines_of(A)
                    B = concrete_B(A, L, r[1])
                    check_B(A, B, nb)
                    valid.append(frozenset(A))
            results[(na, nb)] = valid
            print("NA/NB %d/%d: valid %d (each with an explicit B re-checked)" % (na, nb, len(valid)))
            if args.naive:
                nv = {frozenset(A) for A in itertools.combinations(P, na)
                      if len(lines_of(A)) > 1 and naive_le(*cover_instance(A), nb)}
                assert nv == set(valid), (na, nb)
                print("  --naive: unbounded solver gives the same %d sets" % len(nv))

    # README claims (a), (b) and the gap-5 table row for height <= 1
    assert len(results[(9, 6)]) == 112, "9/6 raw count"
    orb96 = orbits(results[(9, 6)])
    print("9/6 orbits under the 24 signed permutations: sizes", sorted(len(o) for o in orb96),
          "sum", sum(len(o) for o in orb96))
    assert len(results[(10, 6)]) == 4, "10/6 raw count"
    orb106 = orbits(results[(10, 6)])
    assert len(orb106) == 1 and orb106[0] == set(results[(10, 6)])
    print("10/6: the 4 valid sets form one orbit:", True)
    for S in sorted(results[(10, 6)], key=sorted):
        print("  10/6 set", " ".join("(%d,%d,%d)" % p for p in sorted(S)))
    # compare with the committed search.c logs (read as data only)
    nosym = {frozenset(s) for s in parse_all_found(HERE / "logs" / "h1_9_6_nosym.log")}
    same = nosym == set(results[(9, 6)])
    print("9/6 vs logs/h1_9_6_nosym.log (%d FOUND sets): exact set equality %s" % (len(nosym), same))
    assert same
    h1 = {frozenset(s) for s in parse_all_found(HERE / "logs" / "h1_10_6.log")}
    inside = h1 <= set(results[(10, 6)])
    print("10/6: the %d FOUND set(s) of logs/h1_10_6.log are among the 4: %s" % (len(h1), inside))
    assert inside and len(h1) == 1
    for na, nb in [(8, 3), (9, 4), (10, 5), (11, 6), (12, 7), (13, 8)]:
        assert results[(na, nb)] == [], (na, nb)
    print("gap 5 on height<=1: 0 valid for 8/3, 9/4, 10/5, 11/6, 12/7, 13/8")
    print("subset phase: %.1f s" % (time.time() - t0))

    # closure test (README "Closure test")
    for log in ("h1_10_6.log", "control_h2_10_6.log"):
        t1 = time.time()
        C = parse_found(HERE / "logs" / log)
        L, pts = cover_instance(C)
        r = min_cover(L, pts, 6)
        assert r is not None and r[0] <= 6
        check_B(C, concrete_B(C, L, r[1]), 6)
        extra = sorted(pts)
        print("closure %s: |C| %d, lines %d, intersection points outside C %d, min|B|(C) = %d" % (
            log, len(C), len(L), len(extra), r[0]))
        for k in (1, 2):
            nb = len(C) + k - 5
            checked = hits = 0
            for S in itertools.combinations(extra, k):
                A = list(C) + list(S)
                L2, pts2 = cover_instance(A)
                r2 = min_cover(L2, pts2, nb)
                checked += 1
                if r2 is not None:
                    hits += 1
                    check_B(A, concrete_B(A, L2, r2[1]), nb)
                    print("  HIT", A)
            print("  k %d (|A| %d, NB %d): checked %d hits %d" % (k, len(C) + k, nb, checked, hits))
        print("  %.1f s" % (time.time() - t1))
    print("total %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    sys.exit(main())
