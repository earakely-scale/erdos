"""Exact checks for the prime-size balanced shift-2 tiling obstruction."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact_cyclic import cyclotomic, vanishes_at_order


def root_powers(n):
    """The monomial remainders at a primitive n-th root, as integer tuples."""
    phi = cyclotomic(n)
    unit = (1,) + (0,) * (len(phi) - 2)
    powers = []
    power = unit
    for _ in range(n):
        powers.append(power)
        raised = (0,) + power
        power = tuple(c - raised[-1] * f for c, f in zip(raised[:-1], phi[:-1]))
    assert power == unit
    return powers


def mask_value(symbols, weights):
    return tuple(map(sum, zip(*(weights[i] for i in symbols))))


def mixed_zeros(p, q):
    """Enumerate all weight-p zeros for order 3q by exact polynomial remainders."""
    powers = root_powers(3 * q)
    weights = [powers[(q * r + 3 * t) % (3 * q)] for r in range(3) for t in range(q)]
    symbols = range(len(weights))
    split = p // 2
    left_by_value = {}
    for left in combinations_with_replacement(symbols, split):
        left_by_value.setdefault(mask_value(left, weights), []).append(left)
    zeros = set()
    for right in combinations_with_replacement(symbols, p - split):
        opposite = tuple(-v for v in mask_value(right, weights))
        for left in left_by_value.get(opposite, ()):
            if left[-1] <= right[0]:
                zeros.add(left + right)

    step = q // p
    cycles = {
        tuple(r * q + u + j * step for j in range(p))
        for r in range(3) for u in range(step)
    }
    assert zeros == cycles
    # A three-cycle across the layers also vanishes, at the different mass 3.
    assert not any(mask_value((0, q, 2 * q), weights))
    return comb(3 * q + p - 1, p), len(zeros)


def prime_power_control(p):
    # At mass p² a mixed zero can occupy several layers. Take p vertical
    # three-cycles and p-3 horizontal p-cycles, distributing the latter.
    symbols = [(r, t) for t in range(p) for r in range(3)]
    symbols.extend((i % 3, t) for i in range(p - 3) for t in range(p))
    counts = tuple(sum(row == r for row, _ in symbols) for r in range(3))
    phases = [p * r + 3 * t for r, t in symbols]
    assert len(phases) == p * p and all(n % p == 0 for n in counts)
    assert vanishes_at_order(phases, 3 * p)
    phases[0] += p  # Move one occurrence to the next layer.
    assert not vanishes_at_order(phases, 3 * p)
    return counts


def centered_symmetric_pairs(factors, k):
    """Enumerate centered Sidon pairs, testing disjoint gaps by distinct cross sums."""
    points = list(product(*(range(n) for n in factors)))
    index = {g: j for j, g in enumerate(points)}
    addition = [
        [index[tuple((a + b) % n for a, b, n in zip(g, h, factors))] for h in points]
        for g in points
    ]
    negation = [index[tuple(-a % n for a, n in zip(g, factors))] for g in points]
    difference = [[row[negation[h]] for h in range(len(points))] for row in addition]
    sides = []
    for rest in combinations(range(1, len(points)), k - 1):
        side = (0,) + rest
        sums = {addition[a][b] for a, b in combinations_with_replacement(side, 2)}
        if len(sums) == k * (k + 1) // 2:
            sides.append(side)

    valid_pairs = 0
    symmetric = set()
    for a_set in sides:
        for y_set in sides:
            if len({addition[a][y] for a in a_set for y in y_set}) != k * k:
                continue
            valid_pairs += 1
            ya = {difference[y][a] for y in y_set for a in a_set}
            if ya == {negation[g] for g in ya}:
                symmetric.add((a_set, y_set))

    if k == 2:
        assert not symmetric
    else:
        assert k == 3 and all(n % 2 for n in factors)
        expected = set()
        def multiple(g, i):
            return index[tuple(i * a % n for a, n in zip(g, factors))]

        for g in points:
            if multiple(g, 15) == 0 and multiple(g, 3) != 0 and multiple(g, 5) != 0:
                a_set = tuple(sorted((0, multiple(g, 1), multiple(g, 4))))
                y_set = tuple(sorted((0, multiple(g, 2), multiple(g, 8))))
                expected.add((a_set, y_set))
        assert symmetric == expected
    return len(sides), valid_pairs, len(symmetric)


def layer_minimum(p):
    """Minimum for both other sets, by all labelled three-layer compositions."""
    single = min(
        sum(n * (n - 1) for n in (a, b, p - a - b))
        for a in range(p + 1) for b in range(p - a + 1)
    )
    assert 2 * single > p - 1
    return 2 * single


def group_controls(p):
    # A Sidon set with a mixed zero if we only impose the internal condition on A.
    powers = root_powers(3 * p)
    parabola = [(1, t, t * t % p) for t in range(p)]
    sums = {
        ((r + s) % 3, (x + y) % p, (u + v) % p)
        for (r, x, u), (s, y, v) in combinations_with_replacement(parabola, 2)
    }
    value = [powers[(p * r + 3 * t) % (3 * p)] for r, t, _ in parabola]
    assert len(sums) == p * (p + 1) // 2 and not any(map(sum, zip(*value)))

    # A literal exact tiling when the internal differences may repeat.
    a_set = [(0, t, 0) for t in range(p)]
    x_set = [(1, 0, t) for t in range(p)]
    y_set = [(0, 0, t) for t in range(p)]

    def gaps(s, t):
        return [
            ((r - h) % 3, (x - y) % p, (u - v) % p)
            for r, x, u in s for h, y, v in t
        ]

    shifts = gaps(x_set, a_set) + gaps(a_set, x_set) + gaps(y_set, a_set)
    assert len(set(shifts)) == len(shifts) == 3 * p * p
    assert len(set(gaps(a_set, a_set)) - {(0, 0, 0)}) < p * (p - 1)
    return len(sums), len(shifts)


def check_directions():
    p = 5
    affine = {tuple((m * x + b) % p for x in range(p)) for m, b in product(range(p), repeat=2)}
    histogram = Counter()
    for values in product(range(p), repeat=p):
        if values in affine:
            continue
        missing = 1 + sum(
            len({(v - m * x) % p for x, v in enumerate(values)}) == p for m in range(p)
        )
        histogram[missing] += 1
    assert histogram == {1: 2600, 2: 500}

    # Each set is centered. Their combined internal differences are all distinct.
    triple = (
        ((0, 0, 0), (0, 1, 1), (0, 2, 3), (1, 3, 2), (2, 4, 4)),
        ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 3, 1), (1, 0, 0)),
        ((0, 0, 0), (0, 0, 2), (1, 0, 3), (1, 2, 0), (2, 1, 3)),
    )
    moduli = (3, p, p)
    internal = {
        tuple((a - b) % n for a, b, n in zip(g, h, moduli))
        for side in triple for g in side for h in side if g != h
    }
    assert all(len(set(side)) == p for side in triple) and len(internal) == 3 * p * (p - 1)
    counts = []
    for side in triple:
        zeros = set()
        for r, u, v in product(range(3), range(p), range(p)):
            phases = [p * r * c + 3 * (u * x + v * y) for c, x, y in side]
            if vanishes_at_order(phases, 3 * p):
                zeros.add((r, u, v))
        predicted = {
            (0, u, v) for u, v in product(range(p), repeat=2)
            if len({(u * x + v * y) % p for _, x, y in side}) == p
        }
        assert zeros == predicted and len(zeros) <= (p - 1) ** 2 // 2
        counts.append(len(zeros))
    assert counts[0] == (p - 1) ** 2 // 2
    print("nonaffine F5 graphs: missing directions, count", sorted(histogram.items()))
    print("C3 x F5² condition (i) witness: distinct internal differences, zeros of A X Y")
    print(len(internal), *counts)


def main():
    print("mixed primitive characters: p q weight-p-arrays zeros")
    for p, q in ((2, 2), (2, 4), (5, 5), (5, 25), (7, 7)):
        arrays, zeros = mixed_zeros(p, q)
        print(p, q, arrays, zeros)

    print("weight-p² mixed zeros: p and the three layer counts")
    for p in (5, 7):
        print(p, *prime_power_control(p))

    print("centered pairs: group k Sidon-sets disjoint-gap-pairs symmetric")
    for factors, k in (
        ((12,), 2), ((2, 6), 2),
        ((27,), 3), ((3, 9), 3), ((3, 3, 3), 3),
        ((15,), 3), ((3, 15), 3),
    ):
        name = "x".join(map(str, factors))
        print(name, k, *centered_symmetric_pairs(factors, k))

    print("layer capacity: p differences required by X and Y, spaces left by A")
    for p in (5, 7, 11, 13, 17, 19):
        print(p, layer_minimum(p), p - 1)

    print("positive controls: p distinct parabola sums with a mixed zero, exact shifts without (i)")
    for p in (5, 7, 11):
        print(p, *group_controls(p))

    check_directions()


if __name__ == "__main__":
    main()
