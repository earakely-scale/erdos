"""Exact checks for the binary projection and cubic lifting bounds."""

import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
EXPERIMENT = HERE.parents[1]
sys.path.insert(0, str(EXPERIMENT / "lower-hunt"))
from diagnostics import symbol_count
from hosts import is_sidon

field_tables = run_path(str(HERE.parent / "box-occupancy/check_parabola_union.py"))["field_tables"]
exp_minus_bounds = run_path(str(EXPERIMENT / "lower-synthesis/check.py"))["exp_minus_bounds"]


def quotient(point, direction):
    """Coordinates in the quotient by {0, direction}, deleting its pivot bit."""
    pivot = 1 << (direction.bit_length() - 1)
    if point & pivot:
        point ^= direction
    return (point // (2 * pivot)) * pivot + point % pivot


def subset_unions(groups):
    """For each subset of the group indices, form the union of its bit masks."""
    unions = [0] * (1 << len(groups))
    for mask in range(1, len(unions)):
        bit = mask & -mask
        unions[mask] = unions[mask ^ bit] | groups[bit.bit_length() - 1]
    return unions


def all_subset_images(point_images):
    return subset_unions([1 << y for y in point_images])


def linear_values(columns):
    """Images in increasing order of the binary input word."""
    values = [0]
    for column in columns:
        values += [y ^ column for y in values]
    return values


def check_quotients():
    greedy = {}
    subset_count = direction_count = endpoint_count = 0
    for rank in range(5):
        size = 1 << rank
        for target in (rank + 1, rank + 2):
            bins = 1 << target
            # Zero-extending the input words retains all h points.
            for h in range(size + 1):
                assert bins * (1 - exp_minus_bounds(Q(h, bins))[0]) <= h
        maps = []
        for direction in range(1, size):
            values = [quotient(x, direction) for x in range(size)]
            assert set(values) == set(range(size // 2))
            assert [x for x, y in enumerate(values) if y == 0] == [0, direction]
            assert all(values[x ^ y] == values[x] ^ values[y]
                       for x, y in product(range(size), repeat=2))
            maps.append(all_subset_images(values))
        greedy[rank] = []
        for mask in range(1 << size):
            subset_count += 1
            missing = size - mask.bit_count()
            if maps:
                images = [mapping[mask] for mapping in maps]
                missed_pairs = sum(size // 2 - image.bit_count() for image in images)
                assert 2 * missed_pairs == missing * (missing - 1)
                direction_count += len(images)
                greedy[rank].append(max(images, key=int.bit_count))

            image = mask
            for target in reversed(range(rank + 1)):
                bins = 1 << target
                exponent = size // bins
                assert (bins - image.bit_count()) * size**exponent <= bins * missing**exponent
                endpoint_count += 1
                if target:
                    image = greedy[target][image]
    print(f"Binary dimensions 0–4: {subset_count} subsets, {direction_count} direction tests, "
          f"{endpoint_count} iterated vacancy bounds.")
    image_sizes = Counter(len(set(linear_values(cols))) for cols in product(range(16), repeat=4))
    assert image_sizes == {1: 1, 2: 225, 4: 7350, 8: 37800, 16: 20160}
    mean = Q(sum(s*t for s, t in image_sizes.items()), sum(image_sizes.values()))
    assert mean == Q(654811, 65536) < 10 < 16 * (1-exp_minus_bounds(Q(1))[1])
    print(f"All 65,536 binary four-by-four maps: full-space mean image size {mean}.")


def polynomial_product(x, y, modulus):
    """Binary polynomial multiplication modulo a fixed monic polynomial."""
    top = 1 << (modulus.bit_length() - 1)
    value = 0
    while y:
        if y & 1:
            value ^= x
        y >>= 1
        x <<= 1
        if x & top:
            x ^= modulus
    return value


def check_cubics():
    for q, poly in [(2, None), (4, None), (8, 0b1011), (16, 0b10011)]:
        if poly is None:
            _, _, mul = field_tables(q)
        else:
            mul = [[polynomial_product(x, y, poly) for y in range(q)] for x in range(q)]
        # Every nonzero multiplier is a permutation in the polynomial quotient.
        assert all(sorted(row) == list(range(q)) for row in mul[1:])
        cube = [mul[x][mul[x][x]] for x in range(q)]
        for c in range(q):
            graph = [q * x + (cube[x] ^ c) for x in range(q)]
            sums = [u ^ v for u, v in combinations(graph, 2)]
            assert 0 not in sums and len(set(sums)) == q * (q - 1) // 2
            assert all(u ^ u == 0 for u in graph)
        print(f"F_{q}: all {q} cubic translates have {q*(q-1)//2} distinct off-diagonal sums.")


def check_lifts(points, labels, rank, q):
    """Every binary linear map, vertical translate and section in the given example."""
    sum_label = {}
    for i, j in combinations_with_replacement(range(len(points)), 2):
        label = labels[i] ^ labels[j]
        assert sum_label.setdefault(points[i] + points[j], label) == label
    _, _, mul = field_tables(q)
    cube = [mul[x][mul[x][x]] for x in range(q)]
    maps = sections = 0
    for columns in product(range(q * q), repeat=rank):
        values = linear_values(columns)
        fibres = [{} for _ in range(q)]
        for a, label in zip(points, labels):
            cell = values[label]
            x, y = divmod(cell, q)
            fibres[y ^ cube[x]].setdefault(cell, []).append(a)
        occupied = len({values[label] for label in labels})
        assert sum(map(len, fibres)) == occupied <= q * max(map(len, fibres))
        for fibre in fibres:
            for section in product(*fibre.values()):
                assert is_sidon(section)
                sections += 1
        maps += 1
    return maps, sections


def ternary_word(word):
    return sum(3**i for i in range(word.bit_length()) if (word >> i) & 1)


def check_sources():
    cube = [ternary_word(v) for v in range(8)]
    grid = [x + 5*y for y in range(3) for x in range(3)]
    parities = [x % 2 + 2*(y % 2) for y in range(3) for x in range(3)]
    assert symbol_count(cube, 2)[0] == 8 and symbol_count(grid, 2)[0] == 4
    for points, labels, rank in [(cube, range(8), 3), (grid, parities, 2)]:
        for q in (2, 4):
            maps, sections = check_lifts(points, labels, rank, q)
            print(f"{len(points)} integer points, F_{q}: {maps} maps, {sections} strict Sidon sections.")


def check_planted_axes():
    checked = 0
    for rank in range(1, 5):
        split = 1 << (rank // 2)
        axes = [x for x in range(1 << rank) if x < split or x % split == 0]
        rest = sorted(set(range(1 << rank)) - set(axes))
        for mask in range(1 << len(rest)):
            words = axes + [x for i, x in enumerate(rest) if (mask >> i) & 1]
            points = [ternary_word(x) for x in words]
            assert symbol_count(points, 2) == (len(points), rank + 1)
            if rank == 3:
                # Derive all scalar maps directly from the integer equalities.
                true_pairs = list(combinations_with_replacement(range(len(points)), 2))
                preserving = set()
                for labelling in product(range(2), repeat=len(points)):
                    sums = {}
                    if all(sums.setdefault(points[i] + points[j], labelling[i] ^ labelling[j])
                           == labelling[i] ^ labelling[j] for i, j in true_pairs):
                        preserving.add(labelling)
                affine = {tuple(((w & a).bit_count() % 2) ^ b for w in words)
                          for a in range(1 << rank) for b in range(2)}
                assert preserving == affine
            checked += 1
    print(f"{checked} planted-axis sets: distinct point symbols and full affine dimension verified.")


def check_sum_difference_bound():
    points = [ternary_word(v) for v in range(4)]
    assert symbol_count(points, 2)[0] == len(points)
    differences, sums = {}, {}
    for i, (a, b) in enumerate(product(points, repeat=2)):
        differences[a-b] = differences.get(a-b, 0) | (1 << i)
        sums[a+b] = sums.get(a+b, 0) | (1 << i)
    doubled_points = 0
    for a in points:
        doubled_points |= sums[2*a]
    assert (differences[0] & doubled_points).bit_count() == len(points)
    by_difference = subset_unions(list(differences.values()))
    by_sum = subset_unions(list(sums.values()))
    for dmask, dpairs in enumerate(by_difference):
        for smask, spairs in enumerate(by_sum):
            count = (dpairs & spairs).bit_count()
            assert count**2 <= len(points) * dmask.bit_count() * smask.bit_count()
    print(f"Four binary representatives: all {len(by_difference)*len(by_sum)} "
          "choices of the allowed differences and sums satisfy (5).")


def check_random_hits():
    # All Bernoulli samples of F_2^3 with p=1/3, projected to the four-cell plane.
    checked = 0
    weighted_quadruples = 0
    for mask in range(1 << 8):
        points = [ternary_word(i) for i in range(8) if (mask >> i) & 1]
        sums = Counter(a+b for a, b in product(points, repeat=2))
        nontrivial = sum(t*t for t in sums.values()) - 2*len(points)**2 + len(points)
        weighted_quadruples += 2**(8-len(points)) * nontrivial
    assert Q(weighted_quadruples, 3**8) == Q(6**3 - 2*8**2 + 8, 3**4)
    pi = 1 - Q(2, 3)**2
    expected = [3**8 * comb(2, k) * pi**k * (1-pi)**(2-k) for k in range(3)]
    for columns in product(range(4), repeat=3):
        vals = linear_values(columns)
        if len(set(vals)) != 4:
            continue
        images = all_subset_images(vals)
        for c in range(2):
            # In F_2, the vertical translate of the cubic is {(0,c),(1,1+c)}.
            template = (1 << c) | (1 << (2 + (1 ^ c)))
            counts = [0, 0, 0]
            for sample, covered in enumerate(images):
                k = (template & covered).bit_count()
                counts[k] += 2**(8 - sample.bit_count())
            assert counts == expected
            checked += 1
    print(f"{checked} surjective map/translate pairs: exact Bernoulli hit law on all 256 samples.")


def check_progressions():
    length = 10
    max_symbols, max_free = [], []
    for mask in range(1 << length):
        points = [i for i in range(length) if (mask >> i) & 1]
        submasks = [mask ^ (1 << i) for i in points]
        distinct, _ = symbol_count(points, 2)
        max_symbols.append(max([distinct] + [max_symbols[sub] for sub in submasks]))
        free = all((i + j) % 2 or (i + j) // 2 not in points for i, j in combinations(points, 2))
        max_free.append(len(points) if free else max(max_free[sub] for sub in submasks))
        assert max_symbols[mask] <= max_free[mask]
        differences = {a-b for a, b in product(points, repeat=2)}
        sums = {a+b for a, b in combinations_with_replacement(points, 2)}
        assert max_symbols[mask]**3 <= len(differences) * len(sums)
    print(f"All {1 << length} subsets of [0,{length}): the maximum binary class count "
          "over restrictions is bounded by the largest progression-free restriction.")


def check_constants():
    # Opposite signs of the strictly increasing polynomial locate its root x.
    x_lo, x_hi = Q("0.5436890126920"), Q("0.5436890126921")
    assert x_lo + x_lo**2 + x_lo**3 < 1 < x_hi + x_hi**2 + x_hi**3
    a_lo, a_hi = Q("0.60937786343"), Q("0.60937786344")
    assert exp_minus_bounds(a_lo)[0] > x_hi and exp_minus_bounds(a_hi)[1] < x_lo
    c2_lo, c2_hi = (1-x_hi)**2 / a_hi, (1-x_lo)**2 / a_lo
    assert Q("0.5845445142")**2 < c2_lo < c2_hi < Q("0.5845445144")**2
    assert 2 < 4*a_lo < 4*a_hi < 3 and 2*c2_hi < 1
    cap_lo, cap_hi = Q(4, 27) / c2_hi, Q(4, 27) / c2_lo
    assert Q("0.4335718212") < cap_lo < cap_hi < Q("0.4335718214")
    print("0.5845445142 < c < 0.5845445144; 0.4335718212 < 4/(27c²) < 0.4335718214.")


if __name__ == "__main__":
    check_quotients()
    check_cubics()
    check_sources()
    check_sum_difference_bound()
    check_planted_axes()
    check_random_hits()
    check_progressions()
    check_constants()
