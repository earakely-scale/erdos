"""Exact finite checks for the incidence construction in NOTES.md."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, isqrt
from pathlib import Path
from runpy import run_path


EXPERIMENTS = Path(__file__).resolve().parents[1]
prior = run_path(str(EXPERIMENTS / "lower-low-energy" / "check_differences.py"))
is_sidon = prior["is_sidon"]
ruzsa = prior["ruzsa"]


def subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def has_rectangle(edges):
    """Two distinct rows use the same pair of columns."""
    by_row = {}
    for row, col in edges:
        by_row.setdefault(row, []).append(col)
    used = set()
    for cols in by_row.values():
        for pair in combinations(sorted(cols), 2):
            if pair in used:
                return True
            used.add(pair)
    return False


def pair_bound(a, b):
    """Integer upper bound from counting row pairs inside b columns."""
    return (b + isqrt(b*b + 4*b*a*(a-1))) // 2


def plane(p):
    # First nonzero coordinate is 1. Use the same representatives for forms.
    reps = [(1, x, y) for x, y in product(range(p), repeat=2)]
    reps.extend((0, 1, y) for y in range(p))
    reps.append((0, 0, 1))
    return [frozenset(j for j, (a, b, c) in enumerate(reps)
                      if (a*x + b*y + c*z) % p == 0)
            for x, y, z in reps]


def mean_size(h, a, b, p):
    if h == 0:
        return Fraction(0)
    v = p*p + p + 1
    return Fraction(h * min(a, v) * min(b, v) * (p+1), a*b*v)


def check_small_graphs():
    labels = (1, 2, 4, 8)
    offsets = (0, 1, 4, 6)
    cells = tuple(product(labels, offsets))
    assert is_sidon(labels) and is_sidon(offsets)
    optimum = Counter()
    checked = 0
    for edges in subsets(cells):
        h = len(edges)
        a = len({x for x, _ in edges})
        b = len({y for _, y in edges})
        numbers = [16*x + y for x, y in edges]
        rect = has_rectangle(edges)
        assert is_sidon(numbers) == (not rect)
        checked += 1
        if not h:
            continue

        diffs = {x-y for x in numbers for y in numbers}
        d = len(diffs)
        assert max(a*(a-1), b*(b-1), h*(h-a-b+1)) <= d-1
        for p in (2, 3, 5):
            mean = mean_size(h, a, b, p)
            assert mean**8 < 4**8 * d**3
        if not rect:
            assert h <= min(pair_bound(a, b), pair_bound(b, a))
            optimum[a, b] = max(optimum[a, b], h)
    assert [optimum[a, b] for a, b in ((2, 2), (3, 3), (3, 4), (4, 4))] == [3, 6, 7, 9]
    print(f"{checked:,} subsets of the 4 by 4 host: pair sums, difference counts, "
          "incidence bounds; z(4,4) = 9")


def check_planes_and_rows():
    for p, k in ((2, 11), (3, 17), (5, 37), (7, 59)):
        lines_at = plane(p)
        v = p*p + p + 1
        points_on = [{i for i, lines in enumerate(lines_at) if j in lines}
                     for j in range(v)]
        for neighborhoods in (lines_at, points_on):
            assert len(neighborhoods) == v
            assert all(len(s) == p+1 for s in neighborhoods)
            assert all(len(s & t) == 1 for s, t in combinations(neighborhoods, 2))
        assert pair_bound(v, v) == v*(p+1)
        assert mean_size(v*v, v, v, p) == v*(p+1)

        length = k*k
        offsets, modulus = ruzsa(k)
        assert v <= len(offsets) and modulus <= length and is_sidon(offsets, modulus)
        starts = [2*length * 2**i for i in range(k)]
        lifted = [starts[i] + offsets[j] for i, lines in enumerate(lines_at) for j in lines]
        assert len(lifted) == v*(p+1) and is_sidon(lifted)
        pure_gaps = [y-x for x, y in combinations(starts, 2)]
        assert len(set(pure_gaps)) == comb(k, 2)
        if p == 2:
            whole = [x+j for x in starts for j in range(length)]
            ordered = sorted(whole)
            gaps = Counter(y-x for x, y in combinations(ordered, 2))
            assert all(gaps[d] == length for d in pure_gaps)
            assert 1 + 2*len(gaps) == (k*(k-1)+1)*(2*length-1)
        print(f"p={p}, k={k}, L={length}: {len(lifted)} Sidon points, "
              f"{comb(v, 2)} distinct row gaps of multiplicity {length}")
    assert 456**2 > 59**3


def check_random_labels():
    # All injections, independently, of two rows and three columns into the Fano plane.
    graph = plane(2)
    sites = tuple(product(range(2), range(3)))
    offsets = (0, 1, 3)
    hits = Counter()
    trials = 0
    for rows in permutations(range(7), 2):
        for cols in permutations(range(7), 3):
            selected = [(i, j) for i, j in sites if cols[j] in graph[rows[i]]]
            assert not has_rectangle(selected)
            assert is_sidon([8*i + offsets[j] for i, j in selected])
            hits.update(selected)
            trials += 1
    for host in subsets(sites):
        actual = Fraction(sum(hits[site] for site in host), trials)
        assert actual == mean_size(len(host), 2, 3, 2)
    print(f"{trials:,} independent injection pairs, all {2**len(sites)} hole patterns")


def check_template_surplus():
    pairs = 0
    for a, b in ((2, 3), (3, 2)):
        sites = tuple(product(range(a), range(b)))
        hosts = [set(edges) for edges in subsets(sites)]
        for template in hosts:
            if has_rectangle(template):
                continue
            large_side = 1 if b >= a else 0
            used = len({edge[large_side] for edge in template})
            residual = len(template) - used
            draws = [{(rows[i], cols[j]) for i, j in template}
                     for rows in permutations(range(a)) for cols in permutations(range(b))]
            for host in hosts:
                total = bonus = 0
                for draw in draws:
                    kept = host & draw
                    rows = {i for i, _ in kept}
                    cols = {j for _, j in kept}
                    total += len(kept)
                    bonus += len(kept) - max(len(rows), len(cols))
                assert Fraction(total, len(draws)) == Fraction(len(host)*len(template), a*b)
                mean_bonus = Fraction(bonus, len(draws))
                assert mean_bonus <= Fraction(len(host)*residual, a*b)
                assert mean_bonus**2 * max(a, b) <= len(host)**2
                pairs += 1
    print(f"{pairs:,} host/template pairs with arbitrary rectangle-free templates, "
          "both orientations and every relabelling")


def cyclic_assignments(n, v):
    # Independent uniform rotations of both lists have the same one-site marginals
    # as uniform partial matchings. A value of -1 means the label was omitted.
    for left in range(n):
        for right in range(v):
            assignment = [-1]*n
            for i in range(min(n, v)):
                assignment[(left+i) % n] = (right+i) % v
            yield assignment


def row_assignments(k, v):
    # A uniform subset gives the exact two-row inclusion law as well.
    for kept in combinations(range(k), min(k, v)):
        for shift in range(v):
            rows = [-1]*k
            for i, label in enumerate(kept):
                rows[label] = (i+shift) % v
            yield rows


def check_perforated_rows():
    p = 2
    v = 7
    graph = plane(p)
    for k, length, q in ((9, 5, 3), (3, 11, 5), (2, 14, 11)):
        offsets, modulus = ruzsa(q)
        b = len(offsets)
        assert length <= modulus and is_sidon(offsets, modulus)
        sites = {(i, j) for i, j in product(range(k), range(length))
                 if (i + 2*j) % 5 in (0, 1, 3)}
        assignments = list(cyclic_assignments(b, v))
        pair_hits = Counter()
        total = trials = 0
        for shift in range(modulus):
            translated = [(y+shift) % modulus for y in offsets]
            for rows in row_assignments(k, v):
                # For each matched row and translated offset, record whether this
                # source site exists before running through the column assignments.
                candidates = [(i, j, translated[j]) for i in range(k) if rows[i] >= 0
                              for j in range(b) if (i, translated[j]) in sites]
                for cols in assignments:
                    selected = [(i, y) for i, j, y in candidates if cols[j] in graph[rows[i]]]
                    points = [2*length * 2**i + y for i, y in selected]
                    assert is_sidon(points)
                    pair_hits.update((i, i2) for (i, y), (i2, y2) in combinations(selected, 2)
                                     if y == y2)
                    total += len(points)
                    trials += 1
        expected = Fraction(len(sites) * min(k, v) * min(b, v) * (p+1), k*modulus*v)
        assert Fraction(total, trials) == expected
        keep_pair = Fraction(min(b, v)*comb(min(k, v), 2), modulus*v*comb(k, 2))
        whole = sorted(2*length * 2**i + y for i, y in sites)
        gaps = Counter(y-x for x, y in combinations(whole, 2))
        for i, i2 in combinations(range(k), 2):
            overlap = sum((i, y) in sites and (i2, y) in sites for y in range(length))
            assert gaps[2*length * (2**i2 - 2**i)] == overlap
            assert Fraction(pair_hits[i, i2], trials) == overlap*keep_pair
        print(f"k={k}, L={length}, q={q}: {trials:,} translated lifts, exact mean {expected}")


@lru_cache(maxsize=None)
def sidon_labels(labels):
    return is_sidon(labels)


def check_digit_levels():
    for r in (2, 3):
        levels = {}
        for digits in product(range(8), repeat=r):
            levels.setdefault(sum(x*x for x in digits), []).append(digits)
        largest = max(map(len, levels.values()))
        assert 8**r <= (49*r+1)*largest
        for norm, digits in sorted(levels.items()):
            if len(digits) != largest:
                continue
            values = [sum(x * 16**i for i, x in enumerate(point)) for point in digits]
            assert len({x-y for x in values for y in values}) <= 15**r
            summaries = set()
            # A single digit and its complement exhaust unordered bipartitions at r <= 3.
            for pos in range(r if r == 3 else 1):
                axes = [(point[pos], val - point[pos]*16**pos)
                        for point, val in zip(digits, values)]
                best_mean = Fraction(0)
                best_size = best_bonus = 0
                for indices in subsets(range(largest)):
                    edges = [axes[j] for j in indices]
                    rows = tuple(sorted({x for x, _ in edges}))
                    cols = tuple(sorted({y for _, y in edges}))
                    if not (sidon_labels(rows) and sidon_labels(cols)):
                        continue
                    h, a, b = len(edges), len(rows), len(cols)
                    # Once v >= max(a,b), (p+1)/v decreases. Here v(5)=31 > 15.
                    best_mean = max(best_mean, *(mean_size(h, a, b, p) for p in (2, 3, 5)))
                    rect = has_rectangle(edges)
                    assert is_sidon([values[j] for j in indices]) == (not rect)
                    if not rect:
                        best_size = max(best_size, h)
                        best_bonus = max(best_bonus, h - max(a, b))
                summaries.add((best_mean, best_size, best_bonus))
            assert len(summaries) == 1
            mean, size, bonus = summaries.pop()
            expected = {25: (Fraction(9, 7), 3, 0), 41: (3, 7, 0), 50: (3, 9, 0)}
            assert (mean, size, bonus) == expected[norm]
            print(f"r={r}, norm={norm}, n={largest}: best plane mean {mean}, "
                  f"largest rectangle-free lift {size}, largest surplus {bonus}")


def check_augmented_example():
    height = 16
    positions = range(height + 1)
    scaffold = set(positions) | {height*i for i in positions}
    level = {i+16*j for i, j in product(range(8), repeat=2) if i*i+j*j == 25}
    assert level - scaffold == {52, 67}
    assert all(not is_sidon(six) for six in combinations(positions, 6))
    witness = {1, 2, 4, 9, 13, 32, 52, 67, 96, 112, 208, 240}
    assert witness <= scaffold | level and is_sidon(witness)
    assert len(witness & scaffold) == 10 and len(witness) == 12
    print(f"r=2: all {comb(height+1, 6):,} six-offset sets checked; "
          "s(G)=10, s(B union G)=12")


def check_constants():
    assert Fraction(125, 8) < 16  # (1+sqrt(2))^3 < (5/2)^3 < 16
    assert Fraction(4, 27) < Fraction(1, 4)
    base = Fraction(15**3, 8**4)
    assert base == Fraction(3375, 4096) < 1
    r = 512
    level_factor = 49*r+1
    # Eighth power of the first contribution, square of the scaffold contribution.
    assert 4**8 * level_factor**4 * base**r < Fraction(1, 200)**8
    assert Fraction(25*level_factor, 2**r) < Fraction(1, 200)**2
    step = Fraction(level_factor+49, level_factor)
    assert step**4 * base < 1 and step/2 < 1
    print(f"Digit decay base {base}; both contributions below 1/200 from r={r}")


if __name__ == "__main__":
    check_small_graphs()
    check_planes_and_rows()
    check_random_labels()
    check_template_surplus()
    check_perforated_rows()
    check_digit_levels()
    check_augmented_example()
    check_constants()
