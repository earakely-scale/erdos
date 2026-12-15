"""Recover STAB's vertices from the audited inequalities by exact cube clipping."""
import argparse
import itertools
import json
import sys
from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))
from graphs import from_graph6

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def verify_graph(adj, facets):
    n = len(adj)
    units = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    rows = set(facets)
    for i, unit in enumerate(units):
        assert (tuple(-x for x in unit), 0) in rows
        # Together with nonnegativity a maximal clique bound gives x_i <= 1.
        assert any(b == 1 and w[i] == 1 and min(w) >= 0 for w, b in rows)

    # A vertex (p, d) denotes p/d. Its bitmask records tight hyperplanes.
    vertices = {p + (1,): sum(1 << (2*i + p[i]) for i in range(n))
                for p in itertools.product((0, 1), repeat=n)}
    normals = [unit for unit in units for _ in range(2)]
    @cache
    def rank(indices):
        chosen = [normal for j, normal in enumerate(normals) if indices >> j & 1]
        mat = [list(map(Fraction, row)) for row in chosen]
        r = 0
        for col in range(n):
            pivot = next((i for i in range(r, len(mat)) if mat[i][col]), None)
            if pivot is None:
                continue
            mat[r], mat[pivot] = mat[pivot], mat[r]
            for i in range(r + 1, len(mat)):
                if mat[i][col]:
                    c = mat[i][col] / mat[r][col]
                    mat[i] = [a - c*b for a, b in zip(mat[i], mat[r])]
            r += 1
        return r

    for w, b in sorted(rows, key=lambda row: (-sum(row[0]), row)):
        if b == 0:
            continue
        heights = {p: sum(x*y for x, y in zip(w, p)) - b*p[-1] for p in vertices}
        outside = [p for p in vertices if heights[p] > 0]
        if not outside:
            continue
        inside = [p for p in vertices if heights[p] < 0]
        tag = 1 << len(normals)
        normals.append(w)
        new = {p: tight | (tag if heights[p] == 0 else 0) for p, tight in vertices.items()
               if heights[p] <= 0}
        for p in outside:
            for q in inside:
                common = vertices[p] & vertices[q]
                # Distinct endpoints span an edge exactly when their common
                # active hyperplanes meet in a line.
                if common.bit_count() < n - 1 or rank(common) != n - 1:
                    continue
                cross = tuple(heights[p]*y - heights[q]*x for x, y in zip(p, q))
                d = gcd(*cross)
                point = tuple(x // d for x in cross)
                assert point[-1] > 0
                new[point] = common | tag
        vertices = new
    independent = [s for s in range(1 << n)
                   if all(not (s >> i & 1 and adj[i] & s) for i in range(n))]
    expected = {tuple(s >> i & 1 for i in range(n)) + (1,) for s in independent}
    assert set(vertices) == expected
    return len(expected)


def verify_file(audit):
    count = points = 0
    with audit.open() as f:
        for line in f:
            code, rows = json.loads(line)
            adj = from_graph6(code)
            facets = [(tuple(row[:-2]), row[-2]) for row in rows]
            points += verify_graph(adj, facets)
            count += 1
    print(f"reverse H-to-V check: {count} graphs, {points} stable-set vertices")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit", type=Path)
    verify_file(parser.parse_args().audit)
