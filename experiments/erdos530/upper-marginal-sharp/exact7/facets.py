"""Exact facets of STAB and their spanning-support certificates on at most seven vertices."""
import argparse
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd
from pathlib import Path

SEARCH = Path(__file__).resolve().parents[1] / "search"
sys.path.insert(0, str(SEARCH))
from graphs import all_graphs, induced, is_clique, is_connected, to_graph6

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def affine_dimension(masks, n):
    """Dimension of the span of vertex differences, by rational row reduction."""
    if not masks:
        return -1
    base = masks[0]
    basis = {}
    for mask in masks[1:]:
        row = [Fraction((mask >> i & 1) - (base >> i & 1)) for i in range(n)]
        for i in range(n):
            if not row[i]:
                continue
            if i not in basis:
                basis[i] = [v / row[i] for v in row]
                break
            factor = row[i]
            row = [x - factor * y for x, y in zip(row, basis[i])]
    return len(basis)


def hull_facets(adj):
    """Beneath-beyond, starting with 0 and the unit vectors; rows are (w, -b)."""
    n = len(adj)
    sets = [s for s in range(1 << n) if all(not (s >> v & 1 and adj[v] & s)
                                              for v in range(n))]
    # Tight sets are bitsets indexed by the 0/1 vertex mask itself.
    units = [1 << v for v in range(n)]
    unit_bits = sum(1 << s for s in units)
    faces = {tuple(-int(i == j) for i in range(n)) + (0,):
             1 | (unit_bits ^ (1 << units[j])) for j in range(n)}
    faces[(1,) * n + (-1,)] = unit_bits
    for s in sets:
        if s.bit_count() < 2:
            continue
        supp = [v for v in range(n) if s >> v & 1]
        value = {r: r[-1] + sum(r[v] for v in supp) for r in faces}
        visible = [r for r in faces if value[r] > 0]
        inside = [r for r in faces if value[r] < 0]
        tight_bit = 1 << s
        new = {r: mask | (tight_bit if value[r] == 0 else 0)
               for r, mask in faces.items() if value[r] <= 0}
        for p in visible:
            for q in inside:
                ridge = faces[p] & faces[q]
                if ridge.bit_count() < n - 1:
                    continue
                # A ridge lies in exactly two facets. A face of smaller
                # dimension lies in at least three.
                if any(r != p and r != q and ridge & ~mask == 0
                       for r, mask in faces.items()):
                    continue
                row = tuple(value[p] * y - value[q] * x for x, y in zip(p, q))
                divisor = gcd(*row)
                row = tuple(x // divisor for x in row)
                assert row not in new
                new[row] = ridge | tight_bit
        faces = new

    for row, mask in faces.items():
        coeffs = [Fraction(c) for c in row[:-1]]
        rhs = Fraction(-row[-1])
        values = [sum((c for i, c in enumerate(coeffs) if s >> i & 1), Fraction(0))
                  for s in sets]
        assert max(values) == rhs
        tight = [s for s, z in zip(sets, values) if z == rhs]
        assert sum(1 << s for s in tight) == mask
        assert affine_dimension(tight, n) == n - 1
    return sorted(faces)


def hamiltonian(adj):
    n = len(adj)
    for order in itertools.permutations(range(1, n)):
        cycle = (0,) + order
        if all(adj[cycle[i - 1]] >> cycle[i] & 1 for i in range(n)):
            return True
    return False


@cache
def known_reason(adj, w, b):
    n = len(adj)
    if b == 1 and all(c == 1 for c in w) and is_clique(adj, (1 << n) - 1):
        return "clique"
    if all(c == 1 for c in w):
        if (n, b) in ((5, 2), (7, 3)) and hamiltonian(adj):
            return f"C{n}"
        if (n, b) == (7, 2):
            # The nonedges must be contained in the edges of a spanning 7-cycle.
            missing = [((1 << n) - 1) ^ (1 << v) ^ adj[v] for v in range(n)]
            if max(m.bit_count() for m in missing) <= 2:
                for order in itertools.permutations(range(1, n)):
                    p = (0,) + order
                    if all(missing[v] & ~((1 << p[i-1]) | (1 << p[(i+1) % n])) == 0
                           for i, v in enumerate(p)):
                        return "A7"
    if n == 6 and b == 2 and sorted(w) == [1, 1, 1, 1, 1, 2]:
        hub = w.index(2)
        if adj[hub].bit_count() == 5 and hamiltonian(induced(adj, adj[hub])):
            return "W6"
    return None


def relabel(adj, order):
    return tuple(sum(1 << j for j, u in enumerate(order) if adj[v] >> u & 1)
                 for v in order)


@cache
def canonical_support(adj, weights, rhs):
    groups = {}
    for i, w in enumerate(weights):
        groups.setdefault((w, adj[i].bit_count()), []).append(i)
    parts = [groups[k] for k in sorted(groups)]
    best = min(relabel(adj, sum(p, ())) for p in itertools.product(
        *(itertools.permutations(part) for part in parts)))
    return best, tuple(sorted(weights)), rhs


def spanning_copy(smaller, larger):
    """A weight-preserving bijection of the vertices that sends edges to edges."""
    h, w, b = smaller
    g, z, d = larger
    if w != z or b != d or len(h) != len(g):
        return False
    groups = [tuple(i for i, c in enumerate(w) if c == k) for k in sorted(set(w))]
    for p in itertools.product(*(itertools.permutations(s) for s in groups)):
        adj = relabel(g, sum(p, ()))
        if all(x & ~y == 0 for x, y in zip(h, adj)):
            return True
    return False


def facet_label(adj, row):
    weights, b = row[:-1], -row[-1]
    if b == 0:
        assert sorted(weights) == [-1] + [0] * (len(adj) - 1)
        return "nonneg"
    assert min(weights) >= 0 and b > 0
    support = sum(1 << i for i, w in enumerate(weights) if w)
    g = induced(adj, support)
    w = tuple(x for x in weights if x)
    return known_reason(g, w, b) or canonical_support(g, w, b)


def support_name(key):
    adj, weights, rhs = key
    return f"{to_graph6(adj)}:{','.join(map(str, weights))}:{rhs}"


def classify(max_n, audit_path=None):
    graphs = []
    extra = Counter()
    for n in range(1, max_n + 1):
        for adj in all_graphs(n):
            if not is_connected(adj):
                continue
            facets = [(row, facet_label(adj, row)) for row in hull_facets(adj)]
            graphs.append((adj, facets))
            extra.update(key for _, key in facets if not isinstance(key, str))
    ordered = sorted(extra, key=lambda key: (len(key[0]), sum(m.bit_count() for m in key[0]), key))
    minimal = []
    cover = {}
    for key in ordered:
        witness = next((x for x in minimal if spanning_copy(x, key)), None)
        if witness is None:
            minimal.append(key)
            witness = key
        cover[key] = witness

    for n in range(1, max_n + 1):
        level = [f for adj, f in graphs if len(adj) == n]
        counts = Counter(k if isinstance(k, str) else "extra" for f in level for _, k in f)
        direct = sum(all(isinstance(k, str) for _, k in f) for f in level)
        assert len(level) == (1, 1, 2, 6, 21, 112, 853)[n - 1]
        print(f"n={n} connected={len(level)} covered_by_known={direct} other={len(level)-direct} facets={dict(sorted(counts.items()))}")
    for key in ordered:
        print(f"support {support_name(key)} occurrences={extra[key]} source={support_name(cover[key])}")
    print(f"{len(ordered)} distinct additional weighted supports, {len(minimal)} minimal spanning certificates")
    if audit_path:
        with audit_path.open("w") as f:
            for adj, facets in graphs:
                rows = [[*row[:-1], -row[-1], k if isinstance(k, str) else support_name(cover[k])]
                        for row, k in facets]
                print(json.dumps([to_graph6(adj), rows], separators=(",", ":")), file=f)

    return ordered, cover


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, choices=range(1, 8), default=7)
    parser.add_argument("--audit", type=Path, help="write the exact row and its proof source per facet as JSON lines")
    args = parser.parse_args()
    classify(args.max_n, args.audit)


if __name__ == "__main__":
    main()
