"""Exact finite checks for a fixed-size thinning and translated Sidon templates."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial


def plane(p):
    return list(product(range(p), repeat=2))


def add(x, y, p):
    return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)


def sub(x, y, p):
    return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)


def project(matrix, x, p):
    a, b, c, d = matrix
    return ((a * x[0] + b * x[1]) % p, (c * x[0] + d * x[1]) % p)


def subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def is_sidon(items, pair_sum):
    sums = [pair_sum(x, y) for x, y in combinations_with_replacement(items, 2)]
    return len(sums) == len(set(sums))


def weight_checks(p):
    points = plane(p)
    shifts = list(subsets(points))
    templates = [t for t in combinations(points, p)
                 if is_sidon(t, lambda x, y: add(x, y, p))]
    exact_by_size = Counter()
    for template in templates:
        differences = {sub(x, y, p) for x in template for y in template if x != y}
        for zset in shifts:
            weights = Counter(add(t, z, p) for t in template for z in zset)
            energy = sum(w * w for w in weights.values())
            s = len(zset)
            cap = p * s + s * (s - 1)
            missing = sum(sub(z, z1, p) not in differences
                          for z in zset for z1 in zset if z != z1)
            assert sum(weights.values()) == p * s
            assert cap - energy == missing
            if energy == cap:
                exact_by_size[s] += 1
    print(f"F_{p}: {len(templates)} Sidon templates, {len(shifts)} shift subsets; "
          f"energy equalities by size {tuple(exact_by_size[s] for s in range(p*p + 1))}")


def fixed_size_count(sizes, mask, n):
    """Coefficient of x^n for choices hitting precisely the requested cells."""
    coefficients = [1] + [0] * n
    for j, size in enumerate(sizes):
        if mask & (1 << j):
            coefficients = [
                sum(comb(size, i) * coefficients[k - i]
                    for i in range(1, min(size, k) + 1))
                for k in range(n + 1)
            ]
    return coefficients[n]


def thinning_checks():
    p, n = 3, 2
    points = plane(p)
    q = len(points)
    parent = [v for v in points if sum(v) <= 2]
    m = len(parent)
    theta, rho = Fraction(n, m), Fraction(n, q)
    a, d = theta.numerator, theta.denominator
    full_weight = d**m
    n_weight = comb(m, n) * a**n * (d-a)**(m-n)
    cells = {v: j for j, v in enumerate(points)}
    squared_spread = 0
    mean_total = second_total = Fraction()
    maps = list(product(range(p), repeat=4))
    for matrix in maps:
        images = [cells[project(matrix, x, p)] for x in parent]
        sizes = [images.count(j) for j in range(q)]
        squared_spread += sum((q * s - m)**2 for s in sizes)
        means = [1 - (1 - theta)**s for s in sizes]
        mean_total += sum(means)
        second_total += sum(h*h for h in means)

        counts = Counter()
        weights = Counter()
        for subset in subsets(range(m)):
            occupied = set(images[i] for i in subset)
            mask = sum(1 << j for j in occupied)
            k = len(subset)
            weights[mask] += a**k * (d - a)**(m-k)
            if k == n:
                counts[mask] += 1
        assert sum(weights.values()) == full_weight
        assert sum(counts.values()) == comb(m, n)
        for mask in range(1 << q):
            weight = 1
            for j, s in enumerate(sizes):
                vacant = (d - a)**s
                weight *= d**s - vacant if mask & (1 << j) else vacant
            assert weight == weights[mask]
            assert fixed_size_count(sizes, mask, n) == counts[mask]
            conditional = Fraction(counts[mask] * a**n * (d-a)**(m-n), n_weight)
            assert conditional == Fraction(counts[mask], comb(m, n))
        if matrix == (1, 0, 0, 0):
            first, second = 1 << cells[(0, 0)], 1 << cells[(1, 0)]
            both = first | second
            def occupancy(mask):
                return Fraction(sum(k for i, k in counts.items() if i & mask == mask),
                                comb(m, n))
            assert (occupancy(first), occupancy(second), occupancy(both)) == (
                Fraction(4, 5), Fraction(3, 5), Fraction(2, 5))
            assert means[cells[(0, 0)]] == Fraction(19, 27)
            assert means[cells[(1, 0)]] == Fraction(5, 9)
    assert squared_spread == len(maps) * m * q * (q - 1)

    # At rho=2/9 the alternating exponential terms decrease. The endpoints
    # bracket c=1-exp(-rho). The mean squared error is convex in c.
    lo = sum((-1)**(j+1) * rho**j / factorial(j) for j in range(1, 7))
    hi = lo + rho**7 / factorial(7)
    mean = mean_total / (q * len(maps))
    second = second_total / (q * len(maps))
    bound = 8 * rho * theta + 2 * rho**2 * theta**2
    assert lo < hi
    for center in (lo, hi):
        assert second - 2 * center * mean + center**2 <= bound
    print(f"F_3 triangle: {len(maps)} maps, {2**m} thinnings, {comb(m,n)} fixed pairs; "
          f"P(size={n})={Fraction(n_weight,full_weight)}, "
          f"E mu={mean}, E mu^2={second}, E sum(q m_y-M)^2={squared_spread//len(maps)}")
    print("Projection (x,y) -> (x,0): conditioned marginals 4/5 and 3/5, joint 2/5")


def weighted_law():
    p = 3
    points = plane(p)
    parent = [v for v in points if sum(v) <= 2]
    images = [project((1, 0, 0, 0), x, p) for x in parent]
    template = [(i, i*i % p) for i in range(p)]
    shifts = [(0, 0), (1, 2), (0, 2)]
    weights = Counter(add(t, z, p) for z in shifts for t in template)
    # Each retained row has probability 1/3, so every dropped row has weight 2.
    direct = Counter()
    conditioned = Counter()
    for rows in subsets(range(len(parent))):
        occupied = {images[i] for i in rows}
        hits = sum(len(occupied & {add(t, z, p) for t in template}) for z in shifts)
        direct[hits] += 2**(len(parent) - len(rows))
        if len(rows) == 2:
            conditioned[hits] += 1
    law = {0: 1}
    for y, size in Counter(images).items():
        vacant = 2**size
        occupied = 3**size - vacant
        updated = Counter()
        for k, mass in law.items():
            updated[k] += vacant * mass
            updated[k + weights[y]] += occupied * mass
        law = updated
    assert law == direct
    print(f"Weighted cuts: Bernoulli numerator {dict(sorted(direct.items()))} / 729; "
          f"fixed-size counts {dict(sorted(conditioned.items()))} / 15")


def adaptive_lists():
    p = 3
    points = plane(p)
    parent = [v for v in points if sum(v) <= 2]
    templates = [t for t in combinations(points, p)
                 if is_sidon(t, lambda x, y: add(x, y, p))]
    prescribed = [tuple((u, (u*u + d) % p) for u in range(p)) for d in range(p)]
    # For two source points, 0 < 1-exp(-2/9) < 1/3. At tolerance 1/3 exactly
    # the translates hitting both distinct cells are exceptional.
    failure_counts = {}
    for size in (1, 2):
        for image in combinations(points, size):
            bad_masks = {}
            for t in templates:
                bad_masks[t] = sum(
                    1 << i for i, z in enumerate(points)
                    if len(set(image) & {add(a, z, p) for a in t}) == 2
                )
            fixed_mask = 0
            for t in prescribed:
                fixed_mask |= bad_masks[t]
            unions = {0}
            choices = set(bad_masks.values()) | {0}
            for _ in range(p):
                unions = {mask | choice for mask in unions for choice in choices}
            failure_counts[frozenset(image)] = (
                fixed_mask.bit_count(), max(mask.bit_count() for mask in unions))
    matrices = list(product(range(p), repeat=4))
    outcomes = len(matrices) * len(points)
    for sample in combinations(parent, 2):
        fixed_hits = adaptive_hits = 0
        for matrix in matrices:
            image = frozenset(project(matrix, x, p) for x in sample)
            fixed, adaptive = failure_counts[image]
            fixed_hits += fixed
            adaptive_hits += adaptive
        assert Fraction(fixed_hits, outcomes) == Fraction(2, 9)
        assert Fraction(adaptive_hits, outcomes) == Fraction(8, 27)
    print("Shared shift, each of 15 fixed pairs: prescribed triple 2/9, "
          "maximum over lists of at most three 8/27")


def integer_checks():
    p = 17
    points = plane(p)
    parent = [(x, y) for x in range(3) for y in range(3-x)]
    encodings = [x + 16*y for x, y in parent]
    sidon_masks = []
    for subset in subsets(range(len(parent))):
        if is_sidon([encodings[i] for i in subset], int.__add__):
            sidon_masks.append((sum(1 << i for i in subset), len(subset)))
    sizes = {mask: max(k for submask, k in sidon_masks if submask & mask == submask)
             for mask in range(1 << len(parent))}
    templates = [[(u, u*u % p) for u in range(p)], [(u*u % p, u) for u in range(p)]]
    matrices = [(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 2, 2), (2, 3, 1, 2)]
    excesses = Counter()
    for matrix in matrices:
        images = [project(matrix, x, p) for x in parent]
        for sample in combinations(range(len(parent)), 3):
            killed = {sub(parent[i], parent[j], p) for i in sample for j in sample
                      if i != j and images[i] == images[j]}
            for template in templates:
                for z in points:
                    translated = {add(t, z, p) for t in template}
                    retained = [i for i in sample if images[i] in translated]
                    h = len({images[i] for i in retained})
                    excess = sizes[sum(1 << i for i in retained)] - h
                    assert 0 <= 2 * excess <= len(killed)
                    excesses[excess] += 1
    print(f"F_17 integer preimages: excess histogram {dict(sorted(excesses.items()))}")


if __name__ == "__main__":
    weight_checks(3)
    thinning_checks()
    weighted_law()
    adaptive_lists()
    integer_checks()
