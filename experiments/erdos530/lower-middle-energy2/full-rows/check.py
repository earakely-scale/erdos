"""Exact finite checks for the full-row Sidon bound in NOTES.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import ceil, comb, floor, gcd, isqrt, prod
from pathlib import Path
from runpy import run_path
from sys import argv


PRIOR = run_path(str(Path(__file__).resolve().parents[2] / "lower-middle-energy" / "check.py"))
HALF = Q(1, 2)
BOXES = {
    "AP": (0, 1, 2),
    "squares": (1, 16, 49, 64),
    "integer Sidon": (1, 2, 4),
}


def three_hit_floor(eta, distance):
    return max(0, Q(1, 8) - Q(3, 32) / (eta * distance)) / (1 + eta)


def gate_intersection(starts, w):
    """Length of the intersection of the half-circle tests in the intercept."""
    residues = [(w * d) % 1 for d in starts]
    ends = sorted({Q(0), Q(1), *residues, *((r + HALF) % 1 for r in residues)})
    length = Q(0)
    for left, right in zip(ends, ends[1:]):
        middle = (left + right) / 2
        if all((middle - r) % 1 < HALF for r in residues):
            length += right - left
    return length


def uniform_w_intersection(starts, eta):
    """Exact auxiliary integral; between endpoint crossings the length is affine."""
    starts = [d - min(starts) for d in starts]
    cuts = {Q(1), 1 + eta}
    for x, y in combinations(sorted(starts), 2):
        twice_gap = 2 * (y - x)
        for j in range(ceil(twice_gap), floor((1 + eta) * twice_gap) + 1):
            cuts.add(Q(j) / twice_gap)
    cuts = sorted(cuts)
    return sum((b - a) * gate_intersection(starts, (a + b) / 2)
               for a, b in zip(cuts, cuts[1:])) / eta


def check_conditional_estimate():
    triples = [(Q(0), Q(3), Q(6)), (Q(5, 4), Q(17, 4), Q(43, 4)),
               (Q(0), Q(13), Q(41)), (Q(1, 3), Q(85, 3), Q(163, 3))]
    cases = 0
    for starts, eta in product(triples, [Q(1, 3), HALF, Q(3, 4)]):
        pairs = list(combinations(starts, 2))
        pair_prob = [uniform_w_intersection(pair, eta) for pair in pairs]
        for (x, y), p in zip(pairs, pair_prob):
            assert abs(p - Q(1, 4)) <= 1 / (16 * eta * abs(x - y))
        p = uniform_w_intersection(starts, eta)
        assert p == sum(pair_prob) / 2 - Q(1, 4)
        d = min(y - x for x, y in pairs)
        assert p / (1 + eta) >= three_hit_floor(eta, d) > 0
        cases += 1
    print(f"{cases} exact conditional integrals passed the pair and triple bounds.")


def relation(labels):
    """Primitive relation on the three phases, including the common intercept."""
    x, y, z = labels
    coeff = (z - y, x - z, y - x)
    divisor = gcd(*coeff)
    return tuple(n // divisor for n in coeff)


def all_hits_probability(labels, length, m, eta):
    """Exact probability that each of three entire rows hits the physical window."""
    coeff = relation(labels)
    # Density and CDF of the sum of c_i U_i for independent U_i uniform on [0,1/2].
    low = sum(min(0, c) * HALF for c in coeff)
    widths = [abs(c) * HALF for c in coeff]
    high = low + sum(widths)
    volume = prod(widths)
    knots = [(low + sum(included), (-1)**size)
             for size in range(4) for included in combinations(widths, size)]

    def density(z):
        return sum(sign * max(0, z - knot)**2 for knot, sign in knots) / (2 * volume)

    def distribution(z):
        return sum(sign * max(0, z - knot)**3 for knot, sign in knots) / (6 * volume)

    offset_sums = Counter(sum(c * j for c, j in zip(coeff, offsets))
                          for offsets in product(range(length), repeat=3))
    start_spacing = 1 / (1 + eta)
    total = Q(0)
    for offset_sum, count in offset_sums.items():
        a, b = sorted((Q(offset_sum), offset_sum * start_spacing))
        for period in range(ceil((low - b) / m), floor((high - a) / m) + 1):
            shift = period * m
            if a == b:
                mean_density = density(a + shift)
            else:
                mean_density = (distribution(b + shift) - distribution(a + shift)) / (b - a)
            total += count * mean_density
    return total / (8 * m**2)


def clip(polygon, linear):
    """Intersect a rational polygon with the half-plane linear(u,v) >= 0."""
    out = []
    for p, q in zip(polygon, polygon[1:] + polygon[:1]):
        a, b = linear(*p), linear(*q)
        if a >= 0:
            out.append(p)
        if a * b < 0:
            t = a / (a - b)
            out.append(tuple(pj + t * (qj - pj) for pj, qj in zip(p, q)))
    return out


def area(polygon):
    return abs(sum((x * v - y * u for (x, y), (u, v) in
                    zip(polygon, polygon[1:] + polygon[:1])), Q(0))) / 2


def separated_probability(labels, H, distance, m):
    """Area on the actual two-dimensional torus of the three row starts."""
    c1, c2, c3 = relation(labels)
    lo = sum(min(0, c) for c in (c1, c2, c3)) * H
    hi = sum(max(0, c) for c in (c1, c2, c3)) * H
    square = [(Q(0), Q(0)), (H, Q(0)), (H, H), (Q(0), H)]
    total = Q(0)
    for period in range(ceil(lo / m), floor(hi / m) + 1):
        coord = (lambda x, y: x, lambda x, y: y,
                 lambda x, y: (period * m - c1 * x - c2 * y) / c3)
        for first, mid, last in permutations(coord):
            polygon = clip(square, first)
            polygon = clip(polygon, lambda x, y: H - last(x, y))
            polygon = clip(polygon, lambda x, y: mid(x, y) - first(x, y) - distance)
            polygon = clip(polygon, lambda x, y: last(x, y) - mid(x, y) - distance)
            total += area(polygon)
    return total / (m**2 * abs(c3))


def check_boxes(show_fractions):
    length, m, eta, distance = 16, 30, HALF, 3
    H = (length - 1) / (1 + eta)
    tau = three_hit_floor(eta, distance)
    assert tau == Q(1, 24)
    assert 1 + 64 == 16 + 49 and PRIOR["is_sidon"](BOXES["integer Sidon"])
    print("Box            floor(10^6 E[hit triples])   floor(10^6 tau E[separated triples])")

    def report(name, hits, separated):
        print(f"{name:<14} {floor(10**6 * hits):>26}   {floor(10**6 * tau * separated):>36}")
        if show_fractions:
            print(f"  E[hit triples] = {hits}\n  E[separated triples] = {separated}")

    for name, labels in BOXES.items():
        hits = separated = Q(0)
        for triple in combinations(labels, 3):
            p = all_hits_probability(triple, length, m, eta)
            good = separated_probability(triple, H, distance, m)
            assert 0 < tau * good <= p <= (Q(length, 2 * m))**2
            assert separated_probability(triple, Q(m), Q(0), m) == 1
            # For single offsets and m larger than the support, the middle term in
            # c.U is uniform on an interval covering the sum of the other two terms.
            middle = abs(relation(triple)[1])
            assert all_hits_probability(triple, 1, 127, eta) == Q(1, 4 * middle * 127**2)
            hits += p
            separated += good
        # Print short reproducible intervals; the preceding comparisons use full fractions.
        report(name, hits, separated)

    # On three independent real row generators, the three starts can be chosen
    # independently. In each of the six orders, removing the two gaps gives a simplex.
    hits = Q(length, 2 * m)**3
    separated = (max(0, H - 2 * distance) / m)**3
    assert (hits, separated) == (Q(64, 3375), Q(8, 3375))
    assert hits >= tau * separated > 0
    report("free generators", hits, separated)

    # For an AP, with j=0 in every row, two endpoint hits give exactly one good midpoint
    # out of its two possible residues. This independently fixes the density normalization.
    for mod in (3, 7, 30):
        assert all_hits_probability(BOXES["AP"], 1, mod, eta) == Q(1, 8 * mod**2)
    # At L=2 the AP offset sums 0, ±1, ±2 have masses 2, 2 each, 1 each.
    # The corresponding densities for a fixed h in [2/3,1] are 1, 2(1-h)^2, 0.
    assert all_hits_probability(BOXES["AP"], 2, m, eta) == Q(31, 108 * m**2)


def check_lifts_and_count():
    template, m = PRIOR["ruzsa"](5)
    assert PRIOR["is_sidon"](template, m)
    tested = 0
    for labels in BOXES.values():
        length = 5
        for t, v, h, a in product([Q(0), Q(1, 3), Q(8, 3), Q(23, 4)],
                                  [Q(0), Q(1, 2), Q(19, 2)],
                                  [Q(2, 3), Q(5, 6), Q(1)], [Q(0), Q(3, 4)]):
            occupied = {}
            for x in labels:
                row_hits = set()
                for j in range(length):
                    pos = (-x * t - v + h * (j + a)) % m
                    z = floor(pos)
                    if pos - z < HALF:
                        assert z not in row_hits
                        row_hits.add(z)
                        occupied.setdefault(z, 2 * length * x + j)
            for shift in range(m):
                residues = [(z + shift) % m for z in template]
                assert PRIOR["is_sidon"]([occupied[z] for z in residues if z in occupied])
                tested += 1
    for k in range(3, 65):
        for s in range(k + 1):
            surplus = comb(s - 1, 2) if s >= 1 else 0
            assert k * surplus >= 3 * comb(s, 3)
        assert Q(3 * comb(k, 3), k) >= Q(2, 3) * (comb(k, 2) - Q(k, 2))
    for r in range(1, 4):
        labels = [sum(digit * 3**i for i, digit in enumerate(digits))
                  for digits in product(range(2), repeat=r)]
        length = len(labels)
        points = [2 * length * x + j for x in labels for j in range(length)]
        assert PRIOR["additive_energy"](points) == 6**r * (2 * length**3 + length) // 3
        assert len({x - y for x, y in product(points, repeat=2)}) == 3**r * (2 * length - 1)
    print(f"Verified {tested} Sidon pullbacks, the surplus count through K = 64, and three digit boxes.")


def check_constants():
    def squared_coefficient(load):
        return load * ((11 - 2 * load) / 24)**2

    base_sq = Q(4, 27)
    assert squared_coefficient(Q(4, 3)) == base_sq * Q(25, 24)**2
    assert base_sq * Q(1, 24)**2 == Q(3, 108**2)
    best = squared_coefficient(Q(11, 6))
    assert best == Q(1331, 7776) and best > Q(413, 1000)**2 > base_sq
    assert best / base_sq == Q(11, 48)**2 * 22
    print("Gain at load 4/3 = sqrt(3)/108")
    print(f"Optimal coefficient squared = {best}")
    print("Optimal gain = (11 sqrt(22)/48 - 1) * 2/(3 sqrt(3))")

    k, length = 10**4, 10**8
    n = k * length
    q = isqrt(6 * n // 11)
    while not PRIOR["is_prime"](q):
        q += 1
    m, b = q * (q - 1), q - 1
    eta, distance = Q(1, 100), 10**4
    H = (length - 1) / (1 + eta)
    one, two = k * H / m, comb(k, 2) * (H / m)**2
    close = comb(k, 2) * (H**2 - max(0, H - distance)**2) / m**2
    surplus = three_hit_floor(eta, distance) * max(0, Q(2, 3) * (two - one / 2) - 3 * close)
    bound = b * (Q(n, 2 * m) - comb(k, 2) * Q(length, 2 * m)**2 + surplus)
    assert surplus > 0 and bound > 0 and bound**2 > Q(41, 100)**2 * n
    print(f"N = {n}, q = {q}, guaranteed size = {ceil(bound)}")


if __name__ == "__main__":
    check_conditional_estimate()
    check_boxes("--fractions" in argv[1:])
    check_lifts_and_count()
    check_constants()
