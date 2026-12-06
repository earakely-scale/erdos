"""Check the localized difference and sum packing certificates using exact arithmetic."""

import json
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "four-column"))
from profile_certificate import DELETION, PAIRS, SHIFT, TYPES

LETTERS = "ABCDEF"
QUADS = tuple(product(range(len(TYPES)), repeat=4))
SUM = {(p, s): frozenset(a + b for a in TYPES[p] for b in TYPES[s])
       for p, s in PAIRS if p <= s}
ORIENTATIONS = {edge: 1 + int(edge[0] == edge[1]) for edge in SUM}
WEIGHTS = tuple(1 - prod(DELETION[b] for b in t) for t in TYPES)


def read_edge(tag):
    assert len(tag) == 2
    return tuple(LETTERS.index(letter) for letter in tag)


def unordered(p, s):
    return (p, s) if p <= s else (s, p)


def read_mixed(data, denominator):
    allowed = {(a, b) for a, b in product(SUM, repeat=2)
               if (cell(SUM[a]) + 1) % 4 == cell(SUM[b])
               and not {i + 1 for i in SUM[a]} & SUM[b]}
    assert len(allowed) == 36
    weights = {}
    for name, numerator in data.items():
        a, b = map(read_edge, name.split("/"))
        assert (a, b) in allowed and numerator > 0
        weights[a, b] = F(numerator, denominator)
    return weights


def cell(shifts):
    residues = {s % 4 for s in shifts}
    assert len(residues) == 1
    return residues.pop()


@dataclass
class Model:
    shifts: dict
    marginal: dict
    offsets: tuple
    pure: list
    mixed: list

    def resource(self, sign, edge):
        return (cell(self.shifts[edge]) + self.offsets[sign]) % 4


def make_model(shifts, marginal, offsets, rows, denominator, joint):
    """Sign 0 uses the first offset and sign 1 the second. Complete the mixed law."""
    pure = []
    assert len(rows) == 4
    for c, entries in enumerate(rows):
        law = {}
        for numerator, tags in entries:
            edges = tuple(map(read_edge, tags.split()))
            pack = frozenset(edges)
            assert len(pack) == len(edges) and pack not in law and numerator > 0
            assert all(cell(shifts[e]) == c for e in pack)
            assert all(shifts[e].isdisjoint(shifts[f]) for e, f in combinations(pack, 2))
            law[pack] = F(numerator, denominator)
        assert sum(law.values()) == 1
        for e in shifts:
            if cell(shifts[e]) == c:
                assert sum(w for pack, w in law.items() if e in pack) == marginal[e]
        pure.append(law)

    model = Model(shifts, marginal, offsets, pure, [])
    for c in range(4):
        first = [e for e in shifts if model.resource(0, e) == c]
        second = [f for f in shifts if model.resource(1, f) == c]
        law = {(e, f): joint(e, f) for e in first for f in second if joint(e, f)}
        for e in first:
            law[e, None] = marginal[e] / 2 - sum(law.get((e, f), 0) for f in second)
        for f in second:
            law[None, f] = marginal[f] / 2 - sum(law.get((e, f), 0) for e in first)
        law[None, None] = 1 - sum(law.values())
        assert min(law.values()) >= 0
        model.mixed.append({pair: w for pair, w in law.items() if w})
    return model


def moments(model, a):
    """Enumerate each resource law, then take the product across the four resources."""
    b = 1 - a
    first = Counter()
    second = Counter()
    for c in range(4):
        states = []
        for sign, weight in enumerate((a * a, b * b)):
            for pack, mass in model.pure[(c - model.offsets[sign]) % 4].items():
                states.append((weight * mass, [(sign, e) for e in pack]))
        for pair, mass in model.mixed[c].items():
            states.append((2 * a * b * mass, [(s, e) for s, e in enumerate(pair) if e is not None]))
        assert sum(prob for prob, _ in states) == 1
        for prob, entries in states:
            occupied = set()
            for sign, edge in entries:
                offsets = {k + model.offsets[sign] for k in model.shifts[edge]}
                assert model.resource(sign, edge) == c and occupied.isdisjoint(offsets)
                occupied.update(offsets)
                first[sign, edge] += prob
            for i, j in combinations(entries, 2):
                second[i, j] += prob
                second[j, i] += prob
    tags = list(product(range(2), model.shifts))
    for sign, e in tags:
        assert first[sign, e] == (a, b)[sign] * model.marginal[e]
    for i, j in product(tags, repeat=2):
        if model.resource(*i) != model.resource(*j):
            second[i, j] = first[i] * first[j]
    return second


def type_table(second, s1, s2, sums):
    """Coefficient for specified types in order (P,Q,R,S) and four distinct columns."""
    if sums:
        def entry(p, q, r, s):
            e, f = unordered(p, s), unordered(q, r)
            return ORIENTATIONS[e] * ORIENTATIONS[f] * second[(s1, e), (s2, f)]
    else:
        def entry(p, q, r, s):
            return second[(s1, (p, q)), (s2, (r, s))]
    return tuple(entry(*quad) for quad in QUADS)


def check_grid(models, kernel, length):
    """Directly enumerate the coordinate groupings and both possible marks of a sum pair."""
    @cache
    def counts(sums, raw):
        results = Counter()
        ordered = [(x, y) for x, y in product(range(length), repeat=2)
                   if (x + y if sums else x - y) == raw]
        for x, y in ordered:
            results[unordered(x, y)] += 1
        if sums:
            assert all(n == (1 if x == y else 2) for (x, y), n in results.items())
        else:
            assert all(n == 1 for n in results.values())
        return len(ordered)

    @cache
    def line_moments(sums, residue):
        positive_size = length - residue - int(sums)
        return moments(models[int(sums)], F(positive_size, length))

    @cache
    def check_line(sums, raw1, raw2):
        assert raw1 % length == raw2 % length
        residue = raw1 % length
        s1, s2 = (int(k < length) if sums else int(k < 0) for k in (raw1, raw2))
        denominator = counts(sums, raw1) * counts(sums, raw2)
        observed = type_table(line_moments(sums, residue), s1, s2, sums)
        expected = kernel[(raw1 - raw2) // length]
        assert all(x * length**2 == y * denominator for x, y in zip(observed, expected))

    totals = Counter()
    for x, y, z in product(range(length), repeat=3):
        t = (y + z - x) % length
        if len({x, y, z, t}) != 4:
            continue
        j = (x - y - z + t) // length
        check_line(False, x - y, z - t)
        check_line(False, x - z, y - t)
        check_line(True, x + t, y + z)
        totals[j] += 1
    assert all(totals[j] for j in (-1, 0, 1))
    return tuple(totals[j] for j in (-1, 0, 1))


def check_profile(data):
    v = data["direction"]
    cap = sum(x*x for x in v)
    objective = sum(w*x for w, x in zip(WEIGHTS, v))**2 / cap
    assert len(v) == len(TYPES) and min(v) > 0 and objective > F(9, 4)
    loads = [sum(v[p]*v[q] for p, q in PAIRS if h in SHIFT[p, q]) for h in range(-7, 8)]
    assert max(loads) == cap
    marginal = {(p, q): F(v[p]*v[q], cap) for p, q in PAIRS}
    denominator = data["denominator"]
    orbit = read_mixed(data["mixed"], denominator)

    def diff_joint(e, f):
        p, q = e
        r, s = f
        return orbit.get((unordered(p, s), unordered(q, r)), 0)

    def sum_joint(e, f):
        return orbit.get((e, f), F(0)) / (ORIENTATIONS[e] * ORIENTATIONS[f])

    diff = make_model(SHIFT, marginal, (0, -1), data["difference"], denominator, diff_joint)
    sums = make_model(SUM, {e: marginal[e] / ORIENTATIONS[e] for e in SUM},
                      (1, 0), data["sum"], denominator, sum_joint)

    def reverse(edge):
        return edge[::-1] if edge is not None else None

    for c in range(4):
        for pack, w in diff.pure[c].items():
            assert diff.pure[-c % 4][frozenset(map(reverse, pack))] == w
        for (e, f), w in diff.mixed[c].items():
            assert diff.mixed[(-c-1) % 4][reverse(f), reverse(e)] == w

    mid = moments(diff, F(1, 2))
    kernel = {}
    for j, s1, s2 in ((0, 0, 0), (1, 0, 1), (-1, 1, 0)):
        kernel[j] = tuple(4*x for x in type_table(mid, s1, s2, False))
    values = {j: dict(zip(QUADS, weights)) for j, weights in kernel.items()}
    for j, layer in values.items():
        for (p, q, r, s), mass in layer.items():
            assert mass == layer[p, r, q, s] == layer[s, q, r, p]
            assert mass == values[-j][r, s, p, q] == values[-j][q, p, s, r]
            if any(k + j in SHIFT[r, s] for k in SHIFT[p, q]):
                assert not mass
    if v == [1]*6:
        assert values[1][0, 4, 5, 0] / 7**2 == F(2, 1519)

    # Every entry is quadratic in a. These three values certify the polynomial identities.
    for model, uses_sums in ((diff, False), (sums, True)):
        for a in (F(0), F(1, 2), F(1)):
            second = moments(model, a)
            widths = (a, 1-a)
            for s1, s2 in product(range(2), repeat=2):
                observed = type_table(second, s1, s2, uses_sums)
                expected = kernel[s2-s1]
                assert all(x == widths[s1]*widths[s2]*y for x, y in zip(observed, expected))

    grid = check_grid((diff, sums), kernel, 7)
    print(f"v={v}, squared mean per L={objective}, grid j=-1,0,1: {grid}")
    print("  positive type quadruples by j:",
          tuple(sum(x > 0 for x in kernel[j]) for j in (-1, 0, 1)))
    return objective


def check_cuts():
    instances = 0
    for length in range(1, 9):
        for mask in range(1 << length):
            points = {x for x in range(length) if mask & (1 << x)}
            weighted_edges = cuts = 0
            for d in range(1, length):
                starts = {y for y in points if y + d in points}
                n = len(starts)
                weighted_edges += d*n*(n-1)
                for t in range(1, length-d+1):
                    left = sum(y < t for y in starts)
                    cuts += 2*left*(n-left)
            assert weighted_edges == cuts
            instances += 1
    print("finite cut identities:", instances)


def main():
    profiles = json.loads((HERE / "certificate.json").read_text())
    assert [row["direction"] for row in profiles] == [
        [1]*6, [18, 17, 19, 13, 20, 15], [5000*w for w in WEIGHTS]]
    scores = [check_profile(row) for row in profiles]
    assert scores[-1] == sum(w*w for w in WEIGHTS) == F(57975781, 25000000)
    assert max(WEIGHTS) == F(18, 25)
    assert (F(3, 2) / max(WEIGHTS))**2 == F(625, 144) > 4
    check_cuts()


if __name__ == "__main__":
    main()
