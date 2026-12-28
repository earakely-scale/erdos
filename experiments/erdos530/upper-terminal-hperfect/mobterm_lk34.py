"""Erdős #530 P9bu. Both LK10 covers have minimum LK9 set = minimum OCT = 21.

Check the common subdivision, all lifted cycles and the integer hitting trees of
MOBTERM_LK34.md. Run python3 -IB mobterm_lk34.py | cmp - mobterm_lk34.log.
"""
import json
import sys
from itertools import pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import mobterm_lk14 as lk14
import mobterm_lk17 as lk17
import mobterm_lk21 as lk21

assert __debug__, "run without -O"


def edge(u, v):
    return (min(u, v), max(u, v))


def site(v):
    c, t = divmod(v, 100)
    return 191 * (57 + t) + 9 * (5 + c)


def mirror(v):
    c, t = divmod(v, 100)
    return 100 * (10 - c) + t


def row(r):
    return {100 * c + 9 * r for c in range(11)}


def model(paths):
    """v = 100*c + t. Give each edge its oriented path (smaller label first)."""
    extra = {3: range(36, 55), 4: range(28, 64), 5: range(21, 70)}
    columns, lifts, marked = [], {}, set()
    for c in range(11):
        j = min(c, 10 - c)
        col = {100 * c + t for t in set(range(0, 91, 9)) | set(extra.get(j, ()))}
        columns.append(col)
        for a, b in pairwise(sorted(col)):
            lifts[a, b] = list(range(site(a), site(b) + 1, 191))
        for step, starts in {3: [(9, range(36, 46))],
                             4: [(9, range(28, 55)), (2, [44])],
                             5: [(9, range(21, 61)), (2, range(35, 54))]}.get(j, []):
            for t in starts:
                a = 100 * c + t
                marked.add((a, a + step))
    for a, b in marked:
        assert (a, b) not in lifts
        lifts[a, b] = [site(a), site(b)]
    for r in range(11):
        for c in range(11):
            s, d = (r, c + 1) if c < 10 else (10 - r, 0)
            p = paths[edge(11 * r + c, 11 * s + d)]
            a, b = edge(100 * c + 9 * r, 100 * d + 9 * s)
            assert (a, b) not in lifts
            lifts[a, b] = p if p[0] == site(a) else p[::-1]
    return columns, lifts, marked


def check_model(columns, lifts, marked, X, E, covers):
    vertices = set.union(*columns)
    used = {site(v) for v in vertices}
    assert len(used) == len(vertices) and used <= X
    for (a, b), p in lifts.items():
        assert a < b and {a, b} <= vertices
        assert p[0] == site(a) and p[-1] == site(b) and len(p) % 2 == 0
        assert len(set(p)) == len(p) and set(p) <= X and used.isdisjoint(p[1:-1])
        used.update(p[1:-1])
        if (a, b) in marked:
            assert len(p) == 2 and all(frozenset(p) in S for S in covers)
        else:
            assert all(frozenset(e) in E for e in pairwise(p))
        assert edge(mirror(a), mirror(b)) in lifts
        assert (edge(mirror(a), mirror(b)) in marked) == ((a, b) in marked)
    print(f"Common model: {len(vertices)} vertices, {len(lifts)} odd paths, "
          f"{len(marked)} marked edges, {len(used)} sites")


def hitting_sets(rows, limit):
    """Branch on all points of a missed row. Outputs need only cover by inclusion."""
    rows = sorted(set(map(frozenset, rows)), key=lambda r: (len(r), sorted(r)))
    seen, out = set(), set()

    def visit(T):
        if T in seen:
            return
        seen.add(T)
        for R in rows:
            if T.isdisjoint(R):
                if len(T) < limit:
                    for v in sorted(R):
                        visit(T | {v})
                return
        out.add(T)

    visit(frozenset())
    return out, len(seen)


def check_tree(columns, lifts, marked, data):
    def cycle(C, *, odd=False, through=True):
        """Check the closing edge too. Lifts were checked in both hosts."""
        assert len(C) >= 3 and all(type(v) is int for v in C) and len(C) == len(set(C))
        edges = set()
        expanded = []
        for a, b in pairwise(C + C[:1]):
            e = edge(a, b)
            edges.add(e)
            p = lifts[e]
            expanded.extend(p[:-1] if a < b else p[:0:-1])
        assert len(set(expanded)) == len(expanded)
        assert not odd or len(expanded) % 2 == 1
        assert not through or edges & marked
        return edges

    def vertical(k, i):
        P = [v for v in sorted(columns[k]) if 9*i <= v % 100 <= 90 - 9*i]
        if k >= 3:  # take both marked jumps between rows 4 and 6
            P = [v for v in P if v % 100 not in range(37, 45) and v % 100 not in range(46, 54)]
        return P

    def arc(k, r):
        return ([100*c + 9*r for c in range(k, 11)] +
                [100*c + 9*(10-r) for c in range(k+1)])

    # The ten arcs have disjoint interiors. Each closes to an odd cycle.
    for k in (0, 1, 2, 3, 4):
        used = set()
        for r in range(11):
            if r == 5:
                continue
            A = arc(k, r)
            assert used.isdisjoint(A[1:-1]) and columns[k].isdisjoint(A[1:-1])
            used.update(A[1:-1])
            P = vertical(k, min(r, 10-r))
            if r < 5:
                P.reverse()
            assert P[0] == A[-1] and P[-1] == A[0]
            edges = cycle(A + P[1:-1], odd=True, through=k >= 3)
            if k <= 2:
                assert spine_edges(k, min(r, 10-r)) <= edges
            elif k == 4:
                assert {444, 446}.isdisjoint(P)
        assert used == set.union(*(row(r) for r in range(11) if r != 5)) - columns[k]
    # Ten hits can fall unevenly on a mirror pair. At most one of them
    # falls on the cheaper of rows 4 and 6, so one square there survives.
    middle = cycle(sorted(row(5)), odd=True, through=False)
    for r in (4, 6):
        for c in (3, 6):
            a, b = 100*c + 45, 100*c + 9*r
            assert cycle([a, a+100, b+100, b]) & middle
    # Three rectangles from k to column 3, including the bypass of 345.
    for k in (0, 1, 2):
        rectangles = []
        for P in ([336, 345], [345, 354], [336, 337] + list(range(346, 355))):
            a, b = P[0] % 100, P[-1] % 100
            C = ([100*c + a for c in range(k, 3)] + P +
                 [100*c + b for c in range(2, k-1, -1)] +
                 [100*k + t for t in range(b-9, a, -9)])
            edges = cycle(C)
            assert edges & spine_edges(k, 4)
            rectangles.append(set(C))
        assert set.intersection(*rectangles) <= columns[k]
        assert all(k <= v//100 <= 3 and 36 <= v % 100 <= 54
                   for v in set.union(*rectangles))
    print("Checked 50 odd closures, middle row, 4 squares and 9 rectangles")

    local = [[444, 445, 446], list(range(437, 445)) + [446], [444] + list(range(446, 454))]
    for C in local:
        cycle(C, odd=True)
    assert all(v % 100 % 9 != 0 for v in local[1])
    centre = data["centre"]
    for C in centre:
        cycle(C, odd=True)
        assert set(C) <= columns[5]
    band = set(range(528, 563))
    for V, limit in ((band - {536, 545, 554}, 7), (band, 8)):
        rows = [C for C in centre if set(C) <= V]
        out, n = hitting_sets(rows, limit)
        assert not out
        print(f"Band of {len(V)} vertices: {len(rows)} cycles, {n} nodes, need >= {limit+1}")
    masks, n = hitting_sets(centre, 10)
    assert all(9 <= len(M) <= 10 for M in masks)
    full = masks | {M | {v} for M in masks if len(M) == 9 for v in columns[5]}
    print(f"Centre: {len(centre)} cycles, {n} nodes, {len(full)} masks of size <= 10")

    sides = set()
    outer = set.union(*(row(r) for r in (0, 1, 2, 8, 9, 10)))
    for k in (0, 1, 2):
        region = set.union(*columns[k+1:5])
        rows = local + columns[k+1:4]
        for C in data[str(k)]:
            assert cycle(C) & spine_edges(k, 3)
            assert set(C) <= region | columns[k]
            rows.append(set(C) - columns[k])
        out, n = hitting_sets(rows, 5)
        assert all(len(A) == 5 and A.isdisjoint(outer | columns[0]) for A in out)
        print(f"Side k={k}: {len(data[str(k)])} marked cycles, {n} nodes, {len(out)} five-sets")
        sides.update(out)

    for C in data["last"]:
        assert cycle(C) & spine_edges(0, 2)
        assert set(C) <= set.union(*columns[:6])
    for A in sides:
        for M in full:
            # At most 20 deletions, including a compulsory off-row hit on the right.
            assert len((A | M) & outer) + (20 - len(A) - len(M) - 1) < 6
            assert any((A | M).isdisjoint(C) for C in data["last"])
    print(f"Final: {len(data['last'])} marked cycles exclude all {len(sides)} x {len(full)} pairs")


def spine_edges(k, i):
    return {(100*k + 9*r, 100*k + 9*r + 9) for r in range(i, 10-i)}


def main():
    paths, X, E = lk17.base()
    covers = []
    for name, fn, sha in lk17.COVERS:
        S, nb = lk17.host(fn, sha, X, E)
        covers.append(set(map(frozenset, S)))
        T = set(lk21.OCT[name])
        assert T <= X and len(T) == 21 and lk14.bipartite_minus(X, nb, T)
        print(f"{name}: {len(X)} vertices, {len(E)+len(S)} edges, LK21 upper bound 21 checked")
    assert len(covers) == 2
    columns, lifts, marked = model(paths)
    check_model(columns, lifts, marked, X, E, covers)
    check_tree(columns, lifts, marked, json.loads((HERE / "mobterm_lk34.json").read_text()))
    print("Both covers: minimum LK9 set = minimum OCT = 21")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
