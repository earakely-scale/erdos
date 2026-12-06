"""Exact finite examples for the cover-number correction and Singer terminals."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parent.parent


def packing_number(vertex_count, blocks):
    """Maximum number of disjoint members of a family of vertex masks."""
    best = [0] * (1 << vertex_count)
    for block in blocks:
        for used in range(1 << vertex_count):
            if used & block == block:
                best[used] = max(best[used], 1 + best[used ^ block])
    return best[-1]


def check_graphs():
    alpha_table = run_path(str(EXPERIMENTS / "upper-threshold" / "verify_thresholds.py"))["alpha_table"]
    checked = 0
    for n in range(7):
        sizes = [mask.bit_count() for mask in range(1 << n)]
        pairs = [(1 << i) | (1 << j) for i, j in combinations(range(n), 2)]
        probabilities = []
        for q in (Fraction(1, 2), Fraction(23, 25), Fraction(31, 32)):
            a, b = q.numerator, q.denominator
            weights = [a**size * (b-a)**(n-size) for size in sizes]
            assert sum(weights) == b**n
            probabilities.append((q, weights, b**n))
        for graph in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (graph >> i) & 1]
            triples = {e | f for e, f in combinations(edges, 2) if e & f}
            paths = packing_number(n, triples)
            matching = packing_number(n, edges)
            covers = [k - a for k, a in zip(sizes, alpha_table(n, edges))]
            cover = covers[-1]
            witness = min(k for k, t in zip(sizes, covers) if t == cover)
            assert witness <= cover + matching
            assert paths <= cover
            for q, weights, denominator in probabilities:
                expected = Fraction(sum(w*t for w, t in zip(weights, covers)), denominator)
                excess = expected - q**2 * cover
                assert (excess == 0) == (paths == 0)
                assert excess >= q**2 * ((1-q)**2 * paths - (cover - matching))
                assert 16 * cover * excess >= q**2 * (1-q)**4 * paths**2
            checked += 1
    print(f"All {checked:,} labelled graphs with 0 to 6 vertices at three retention probabilities")


def check_singer_terminals():
    previous = run_path(str(EXPERIMENTS / "check.py"))
    v, residues = previous["singer"](11)
    assert previous["is_sidon_mod"](residues, v)
    k = len(residues)
    assert (v, k) == (133, 12)
    threshold = 3
    for M in (v, v + 1, v + 26, 2*v - 2, 2*v):
        translations = []
        for shift in range(v):
            representatives = [(r + shift) % v + 1 for r in residues]
            twins = [a for a in representatives if a + v <= M]
            translations.append((representatives, twins))
        average = Fraction(k * (M-v), v)
        assert sum(len(twins) for _, twins in translations) == v * average
        base, twins = min(translations, key=lambda row: abs(len(row[1]) - average))
        assert abs(len(twins) - average) < 1
        U = sorted(base + [a + v for a in twins])
        actual = {points for points in combinations(U, 4) if points[0]+points[3] == points[1]+points[2]}
        rectangles = {tuple(sorted((a, b, a+v, b+v))) for a, b in combinations(twins, 2)}
        assert actual == rectangles
        edges = []
        while True:
            # Rule 4 on the active four-sets. All earlier rule triggers are empty.
            degree = {}
            for quadruple in actual:
                for pair in combinations(quadruple, 2):
                    degree[pair] = degree.get(pair, 0) + 1
            eligible = [pair for pair, count in degree.items() if count >= threshold**2]
            if not eligible:
                break
            assert all(b-a == v for a, b in eligible)
            edge = min(eligible)
            edges.append(edge)
            actual = {quadruple for quadruple in actual if not set(edge).issubset(quadruple)}
        assert all(sum(a in quadruple for quadruple in actual) < threshold**3 for a in U)
        assert len(edges) == max(0, len(twins) - threshold**2)
        assert len(set(x for edge in edges for x in edge)) == 2 * len(edges)
    print("Five lifted Singer examples modulo 133, including the full double lift")


def check_incidence_packing():
    # A repeated seed sum and three-term progressions exercise the weak seed.
    # In the reflected copy, distinct incidences at the same distance can survive.
    seed = {1, 2, 3, 4, 8, 16, 32}
    outsiders = {100 - a for a in seed}
    pairs = [(x, a) for x in outsiders for a in seed]
    edges = {frozenset((a, 100-a)) for a in seed}
    seed_differences = {abs(a-b) for a, b in combinations(seed, 2)}
    seed_sums = [a+b for a, b in combinations(seed, 2)]
    assert len(set(seed_sums)) < len(seed_sums)
    saw_double = saw_exception = saw_bad_comparison = False
    for threshold in range(2, len(seed) + 1):
        maps = Counter((sign, x-sign*a) for x, a in pairs for sign in (-1, 1))
        heavy = {g for g, count in maps.items() if count >= threshold}
        listed = heavy | {(sign, -sign*c) for sign, c in heavy}
        safe = {x for x in outsiders if sum(sign*x+c in seed for sign, c in listed) <= 1}
        saw_exception |= safe != outsiders
        by_distance = defaultdict(list)
        for x, a in pairs:
            d = abs(x-a)
            if x in safe and d not in seed_differences and frozenset((x, a)) not in edges:
                by_distance[d].append((x, a))
        for incidences in by_distance.values():
            discard = set()
            for (x, a), (y, c) in combinations(incidences, 2):
                vertices = {x, a, y, c}
                sign = 1 if y-c == a-x else -1
                shift = c-sign*x
                assert sign*a+shift == y
                if (len(vertices) < 4 or not any(e <= vertices for e in edges)
                        or frozenset((x, y)) in edges or (sign, shift) not in listed):
                    discard.update(((x, a), (y, c)))
            saw_bad_comparison |= bool(discard)
            survivors = set(incidences) - discard
            assert len(survivors) <= 2
            if len(survivors) == 2:
                saw_double = True
                (x, a), partner = sorted(survivors)
                [(sign, c)] = [(sign, c) for sign, c in listed if sign*x+c in seed]
                assert (sign*a+c, sign*x+c) == partner
    assert saw_double and saw_exception and saw_bad_comparison
    print("Reflected non-Sidon seed at six heavy-map thresholds, including surviving doubles")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_graphs()
    check_singer_terminals()
    check_incidence_packing()
