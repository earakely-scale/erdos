"""Exact finite checks for weighted sum and difference counts of binary-labelled points."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt


def subsets(points):
    for size in range(len(points) + 1):
        yield from combinations(points, size)


def binary_labels(points):
    """Evaluate every scalar sum-preserving binary function on every point."""
    first = {}
    relations = set()
    for i, j in combinations_with_replacement(range(len(points)), 2):
        pair = (1 << i) ^ (1 << j)
        previous = first.setdefault(points[i] + points[j], pair)
        relations.add(previous ^ pair)
    maps = [bits for bits in range(1 << len(points))
            if all((bits & r).bit_count() % 2 == 0 for r in relations)]
    return {a: sum(((bits >> i) & 1) << j for j, bits in enumerate(maps))
            for i, a in enumerate(points)}


def multiplicities(points):
    gaps, sums = Counter(), Counter()
    for a, b in product(points, repeat=2):
        gaps[a - b] += 1
        sums[a + b] += 1
    return gaps, sums


def blocks(points, labels):
    """The sum-by-gap incidence matrices, with their row and column labels checked."""
    assert len(set(labels.values())) == len(points)
    result = defaultdict(set)
    gap_labels, sum_labels = {}, {}
    for a, b in product(points, repeat=2):
        w = labels[a] ^ labels[b]
        d, s = a - b, a + b
        assert gap_labels.setdefault(d, w) == w and sum_labels.setdefault(s, w) == w
        assert (d, s) not in result[w]
        result[w].add((d, s))
    return result


def cube_generators(points):
    """Strip the factor at the gap between the two smallest points in each layer."""
    if not points:
        return None
    level = set(points)
    steps = []
    while len(level) > 1:
        a, b = sorted(level)[:2]
        step = b - a
        lower = set()
        while level:
            x = min(level)
            level.remove(x)
            if x + step not in level:
                return None
            level.remove(x + step)
            lower.add(x)
        steps.append(step)
        level = lower
    digit_sums = {sum(e * step for e, step in zip(word, steps))
                  for word in product(range(3), repeat=len(steps))}
    if len(digit_sums) != 3**len(steps):
        return None
    return tuple(steps)


def check_intrinsic(points, labels, *, expand=False):
    h = len(points)
    gaps, sums = multiplicities(points)
    total = sum(gaps[a - b] * sums[a + b] for a, b in product(points, repeat=2))
    if expand:
        direct = sum(a - b == c - d and a + b == e + f
                     for a, b, c, d, e, f in product(points, repeat=6))
        assert total == direct
    occupancy_energy = holes = 0
    rectangles = True
    image = set(labels.values())
    matrix_blocks = blocks(points, labels)
    for w, edges in matrix_blocks.items():
        dw = {d for d, _ in edges}
        sw = {s for _, s in edges}
        n = len(edges)
        assert n == len(image & {x ^ w for x in image}) <= h
        assert all(sum(sums[s] for row, s in edges if row == d) <= n for d in dw)
        assert all(sum(gaps[d] for d, column in edges if column == s) <= n for s in sw)
        occupancy_energy += n * n
        holes += sum(gaps[d] * sums[s] for d, s in product(dw, sw) if (d, s) not in edges)
        rectangles &= len(dw) * len(sw) == n
    assert total + holes == occupancy_energy <= h**3
    if points:
        origin = next(iter(image))
        affine = all(x ^ y ^ origin in image for x, y in product(image, repeat=2))
        assert (occupancy_energy == h**3) == affine
        assert (total == h**3) == (affine and rectangles)
        assert (total == h**3) == (cube_generators(points) is not None)
        assert (total == h**3) == all(gaps[a - b] * sums[a + b] == h
                                     for a, b in product(points, repeat=2))
        if total == h**3:
            assert {min(points) + max(points) - a for a in points} == set(points)
            if h >= 2:
                a, b = sorted(points)[:2]
                w = labels[a] ^ labels[b]
                assert {d for d, _ in matrix_blocks[w]} == {b - a, a - b}
        if all(min(points) + max(points) - a in labels for a in points):
            for cutoff in set(gaps.values()):
                heavy = sum(r for r in gaps.values() if r >= cutoff)
                assert 2 * heavy * cutoff**2 <= h**2 * (cutoff**2 + h)
    return total, occupancy_energy


def check_weights():
    points = (0, 1, 3, 4)
    gaps, sums = (sorted(counts) for counts in multiplicities(points))
    edges = [(gaps.index(a-b), sums.index(a+b)) for a, b in product(points, repeat=2)]
    sharp = signed = 0
    for weights in product((-1, 0, 1), repeat=len(gaps)):
        # Duality checks every real vector of sum weights for this difference vector.
        response = [0] * len(sums)
        for i, j in edges:
            response[j] += weights[i]
        squared = sum(x*x for x in response)
        bound = len(points) * sum(x*x for x in weights)
        assert squared <= bound
        sharp += squared == bound and squared > 0
        signed += 1
    assert sharp > 0

    def pair_masks(keys, position):
        result = [0]
        for i in range(len(keys)):
            one = sum(1 << k for k, edge in enumerate(edges) if edge[position] == i)
            result += [mask | one for mask in result]
        return result

    by_gap = pair_masks(gaps, 0)
    by_sum = pair_masks(sums, 1)
    for i, left in enumerate(by_gap):
        for j, right in enumerate(by_sum):
            assert (left & right).bit_count()**2 <= len(points) * i.bit_count() * j.bit_count()
    print(f"Four-point cube: {signed:,} signed difference weights against all real sum weights, "
          f"{sharp:,} nonzero sharp vectors and {len(by_gap)*len(by_sum):,} indicator pairs.")


def check_cubes():
    for dimension in range(7):
        labels = {sum(3**j for j in range(dimension) if word & (1 << j)): word
                  for word in range(1 << dimension)}
        points = tuple(labels)
        gaps, sums = multiplicities(points)
        for a, b in product(points, repeat=2):
            k = (labels[a] ^ labels[b]).bit_count()
            assert gaps[a - b] == 2**(dimension-k) and sums[a + b] == 2**k
        assert check_intrinsic(points, labels) == (len(points)**3, len(points)**3)
    assert check_intrinsic((0, 1, 3), {0: 0, 1: 1, 3: 2}, expand=True) == (21, 21)
    assert check_intrinsic((0, 1, 4, 10), {0: 0, 1: 1, 4: 2, 10: 3}, expand=True) == (40, 64)
    for dimension in range(129):
        size = 2**dimension
        for k in (1, 2, 3, 4, 8):
            heavy = sum(comb(dimension, z) for z in range(dimension + 1)
                        if 4**z > k*k*size)
            assert 2*k*k*heavy <= (k*k+1)*size
    print("Digit cubes through dimension 6 attain equality pair by pair. "
          "Binomial gap tails satisfy (9) through dimension 128. "
          "The two strict examples give 21 = 21 < 27 and 40 < 64 = 64.")


def check_cube_subsets():
    host = sorted(sum(3**i for i in subset) for subset in subsets(range(4)))
    counts = Counter()
    for points in subsets(host):
        if not points:
            continue
        gaps, sums = multiplicities(points)
        total = sum(gaps[a-b] * sums[a+b] for a, b in product(points, repeat=2))
        generators = cube_generators(points)
        assert (total == len(points)**3) == (generators is not None)
        if generators is not None:
            rebuilt = {points[0] + sum(steps) for steps in subsets(generators)}
            assert rebuilt == set(points)
            counts[len(points)] += 1
    print(f"All {2**len(host)-1:,} nonempty subsets of the four-digit cube: "
          f"geometric equality cases by size {dict(sorted(counts.items()))}.")


def ceil_sqrt(n):
    root = isqrt(n)
    return root + (root * root != n)


def check_ambient(A, C, gaps, sums):
    n, h = len(A), len(C)
    hist = Counter(gaps[a - b] * sums[a + b] for a, b in product(C, repeat=2))
    # Multiply by sqrt(h) and round each term upward to certify the radical sum.
    precision = 10**6
    upper = sum(count * ceil_sqrt(precision**2 * h * value) for value, count in hist.items())
    assert upper <= precision * h * n**2
    count = 0
    for value, multiplicity in sorted(hist.items(), reverse=True):
        count += multiplicity
        assert value * count**2 <= h * n**4

    overlaps = Counter(a + b for a, b in product(A, C))
    largest = max(overlaps.values(), default=0)
    for cutoff in range(1, n + 2):
        support = sum(r >= cutoff for r in gaps.values())
        light = sum(r for r in gaps.values() if r < cutoff)
        # For the first inequality the right side is independent of the centre.
        assert max(0, h * largest - 2 * light)**2 <= h * support**2
        for overlap in set(overlaps.values()):
            assert max(0, overlap**2 - 2 * light)**2 <= overlap * support**2
    return len(hist)


def check_signed_reflections():
    ambient = (0, 1, 3, 4, 6)
    section = (0, 1, 3, 4)
    gaps, sums = multiplicities(ambient)
    sections = {u: [b for b in section if u-b in ambient] for u in sums}
    cases = 0
    for selected in subsets(sorted(gaps)):
        D = set(selected)
        missed = {(a, b) for a, b in product(ambient, repeat=2) if a-b not in D}
        for u, overlap in sections.items():
            translated = {u+d for d in D}
            bad = [(a, b) for a, b in product(section, overlap) if a+b not in translated]
            reflected = {(a, u-b) for a, b in bad}
            assert len(reflected) == len(bad) and reflected <= missed
            residual = max(0, len(section)*len(overlap) - 2*len(missed))
            assert residual**2 <= len(section)*len(D)**2
            cases += 1
    print(f"Reflection injection: {2**len(gaps):,} arbitrary signed gap masks, "
          f"{cases:,} mask/centre combinations on the five-point ambient set.")


def check_restrictions():
    interval = tuple(range(9))
    separated = set()
    intrinsic_equalities = 0
    for points in subsets(interval):
        labels = binary_labels(points)
        if len(set(labels.values())) == len(points):
            separated.add(points)
            total, _ = check_intrinsic(points, labels, expand=True)
            intrinsic_equalities += total == len(points)**3

    cases = tails = 0
    for ambient in subsets(interval):
        gaps, sums = multiplicities(ambient)
        for section in subsets(ambient):
            if section in separated:
                tails += check_ambient(ambient, section, gaps, sums)
                cases += 1
    print(f"Nine-point interval: {len(separated):,} binary-separable subsets, "
          f"{intrinsic_equalities:,} attaining h^3 including the empty set. "
          f"All direct sextuple counts agree. Checked {cases:,} ambient/section pairs, "
          f"{tails:,} product breakpoints, and every reflection centre at every gap cutoff.")


def check_middle_family():
    for dimension in range(1, 7):
        levels = defaultdict(dict)
        for word in product((-1, 0, 1), repeat=dimension):
            value = sum(x * 5**i for i, x in enumerate(word))
            levels[sum(x*x for x in word)][value] = word
        core = max(levels.values(), key=len)
        n = len(core)
        assert n * (dimension + 1) >= 3**dimension
        assert set(core) == {-x for x in core}
        assert len({tuple(x % 3 for x in word) for word in core.values()}) == n
        gaps, sums = multiplicities(core)
        assert gaps == sums and len(gaps) <= 5**dimension
        assert all(sums[2*a] == 1 for a in core)
        energy = sum(r*r for r in gaps.values())
        assert n**4 <= 5**dimension * energy <= 5**dimension * 19**dimension
        # Compare all equal real sums to coordinatewise sums directly.
        digit_sums = {}
        for a, b in combinations_with_replacement(core, 2):
            word = tuple(x+y for x, y in zip(core[a], core[b]))
            assert digit_sums.setdefault(a+b, word) == word

        m = isqrt(isqrt(n**3))
        separation = 4 * max(map(abs, core)) + 1
        outliers = tuple(separation * 5**i for i in range(m))
        ambient = tuple(core) + outliers
        mixed_sums = {x+y for x, y in product(outliers, core)}
        mixed_gaps = {x-y for x, y in product(outliers, core)}
        assert len(mixed_sums) == len(mixed_gaps) == m*n and min(mixed_gaps) > 0
        augmented_gaps, augmented_sums = multiplicities(ambient)
        assert all(augmented_sums[s] == 2 for s in mixed_sums)
        assert all(augmented_sums[x+y] == (1 if x == y else 2)
                   for x, y in combinations_with_replacement(outliers, 2))
        assert all(augmented_sums[2*a] == 1 for a in ambient)
        augmented_energy = sum(r*r for r in augmented_gaps.values())
        assert energy <= augmented_energy <= energy + 4*m*len(ambient)**2
    print("Ternary squared-norm levels through dimension 6: symmetry, progression-freeness, "
          "energy bounds, ternary labels and isolated outliers verified.")


if __name__ == "__main__":
    check_weights()
    check_cubes()
    check_cube_subsets()
    check_restrictions()
    check_signed_reflections()
    check_middle_family()
