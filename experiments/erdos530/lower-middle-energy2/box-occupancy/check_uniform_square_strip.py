"""Exact finite-map checks for scalar discrepancies and occupied plane cells."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def directions(p):
    return [(1, slope) for slope in range(p)] + [(0, 1)]


def evaluate(row, point, p):
    return (row[0] * point[0] + row[1] * point[1]) % p


def subsets(values):
    return [subset for size in range(len(values) + 1)
            for subset in combinations(values, size)]


def sum_squares(values):
    return sum(value * value for value in values)


def check_ternary_occupancy():
    p = 3
    plane = list(product(range(p), repeat=2))
    sources = subsets(range(len(plane)))
    scalar_sets = subsets(range(p))
    forms = directions(p)
    cases = 0
    for first, second in product(plane, repeat=2):
        images = [(evaluate(first, x, p), evaluate(second, x, p)) for x in plane]
        for source in sources:
            n = len(source)
            fibres = Counter(images[i] for i in source)
            plane_pairs = sum_squares(fibres.values())
            for h in forms:
                mass = [0] * p
                cells = [0] * p
                for y, multiplicity in fibres.items():
                    t = evaluate(h, y, p)
                    mass[t] += multiplicity
                    cells[t] += 1
                # n² times the discrepancy. This expression also covers n = 0.
                delta_num = p * sum_squares(mass) - n * n
                for labels in scalar_sets:
                    k = len(labels)
                    m = sum(mass[t] for t in labels)
                    j = sum(cells[t] for t in labels)
                    assert (p * m - k * n) ** 2 <= k * (p - k) * delta_num
                    assert m * m <= j * plane_pairs
                    cases += 1
    assert cases == 1_327_104
    print(f"F_3: both occupancy inequalities on {cases:,} source/map/direction/set choices")


def check_affine_strips():
    p = 5
    plane = list(product(range(p), repeat=2))
    squares = {u * u % p for u in range(p)}
    strip = [(x, y) for x, y in plane if y in squares]
    scalar_strips = set()
    for scale, offset in product(range(1, p), range(p)):
        labels = {(scale * value + offset) % p for value in squares}
        for h in directions(p):
            scalar_strips.add(frozenset(y for y in plane if evaluate(h, y, p) in labels))

    regular_images = set()
    for first, second in product(plane, repeat=2):
        regular = (first[0] * second[1] - first[1] * second[0]) % p != 0
        image = {(evaluate(first, x, p), evaluate(second, x, p)) for x in strip}
        for a, b in plane:
            shifted = frozenset(((x + a) % p, (y + b) % p) for x, y in image)
            if regular:
                regular_images.add(shifted)
            else:
                assert any(shifted <= candidate for candidate in scalar_strips)
    assert regular_images == scalar_strips
    assert len(regular_images) == 60
    print(f"F_5: all {p ** 6:,} affine maps, {len(regular_images)} distinct full-rank strips")


def box_squared_line_weights(points, p):
    differences = Counter(((x - u) % p, (y - v) % p)
                          for (x, y), (u, v) in product(points, repeat=2))
    energy = sum_squares(differences.values())
    assert energy == 344 ** 2
    diagonal = differences.pop((0, 0))
    assert diagonal == len(points)
    by_line = defaultdict(list)
    for (x, y), weight in differences.items():
        direction = (1, y * pow(x, -1, p) % p) if x else (0, 1)
        by_line[direction].append(weight)
    assert max(map(len, by_line.values())) == 14
    weight_square_sum = sum(sum(weights) ** 2 for weights in by_line.values())
    assert weight_square_sum <= 14 * (energy - len(points) ** 2)
    return weight_square_sum


def moments(histogram):
    total = sum(histogram.values())
    mean = sum(value * count for value, count in histogram.items()) / total
    variance = sum((value - mean) ** 2 * count for value, count in histogram.items()) / total
    return mean, variance


def check_tails(histogram, center, coefficient, *, two_sided):
    deviations = Counter()
    for value, count in histogram.items():
        delta = value - center
        deviations[abs(delta) if two_sided else delta] += count
    total = sum(deviations.values())
    tail = 0
    for tolerance, count in sorted(deviations.items(), reverse=True):
        if tolerance <= 0:
            break
        tail += count
        assert tail * tolerance ** 2 <= total * coefficient


def check_full_box():
    p = 17
    points = list(product(range(8), repeat=2))
    n = len(points)
    rows = list(product(range(p), repeat=2))
    forms = directions(p)
    values = {row: [evaluate(row, x, p) for x in points] for row in rows}
    # Cache the scalar counts for hL. Plane collisions are counted from the images.
    scalar_delta = {}
    for row, heights in values.items():
        squared_mass = sum_squares(Counter(heights).values())
        scalar_delta[row] = p * squared_mass - n ** 2

    directional = [Counter() for _ in forms]
    maxima_by_rank = [Counter() for _ in range(3)]
    plane_collisions = Counter()
    for (a, b), (c, d) in product(rows, repeat=2):
        fibres = Counter(zip(values[a, b], values[c, d]))
        plane_collisions[sum_squares(fibres.values())] += 1
        maximum = 0
        for i, (s, t) in enumerate(forms):
            composed = ((s * a + t * c) % p, (s * b + t * d) % p)
            delta_num = scalar_delta[composed]
            directional[i][delta_num] += 1
            maximum = max(maximum, delta_num)
        rank = 2 if (a * d - b * c) % p else int(any((a, b, c, d)))
        maxima_by_rank[rank][maximum] += 1

    assert sum(plane_collisions.values()) == p ** 4 == 83_521
    assert all(hist == directional[0] for hist in directional)
    delta_hist = {Fraction(v, n ** 2): count for v, count in directional[0].items()}
    q_hist = {Fraction(v, n): count for v, count in plane_collisions.items()}
    mean_delta, var_delta = moments(delta_hist)
    mean_q, var_q = moments(q_hist)
    squared_weights = box_squared_line_weights(points, p)
    assert mean_delta == Fraction(p - 1, n) == Fraction(1, 4)
    assert mean_q == 1 + Fraction(n - 1, p ** 2) == Fraction(352, 289)
    assert var_delta == Fraction((p - 1) * squared_weights, n ** 4)
    assert var_q == Fraction((p ** 2 - 1) * squared_weights, p ** 4 * n ** 2)
    maxima = [Counter({Fraction(v, n ** 2): count for v, count in hist.items()})
              for hist in maxima_by_rank]
    assert maxima == [{16: 1}, {16: 5_184}, {Fraction(9, 8): 78_336}]

    check_tails(maxima[0] + maxima[1] + maxima[2], mean_delta,
                Fraction(14 * (p ** 2 - 1) * 344 ** 2, n ** 4), two_sided=False)
    check_tails(q_hist, mean_q, Fraction(14 * (p ** 2 - 1) * 344 ** 2, p ** 4 * n ** 2),
                two_sided=True)
    print(f"F_17: {p ** 4:,} maps, E[Delta_h] = {mean_delta}, E[Q/n] = {mean_q}")
    print(f"       Var(Delta_h) = {var_delta}, Var(Q/n) = {var_q}")
    print("       max Delta_h = 9/8 on 78,336 invertible maps and 16 on 5,185 singular maps")


if __name__ == "__main__":
    check_ternary_occupancy()
    check_affine_strips()
    check_full_box()
