"""Exact margins and finite checks for the reflected Sidon construction."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod
from pathlib import Path
from runpy import run_path


PROBLEM = Path(__file__).resolve().parent.parent
host = run_path(str(PROBLEM / "upper-hosts" / "check.py"))
partitions = run_path(str(PROBLEM / "upper-fibre-dichotomy" / "blocks.py"))["partitions"]
ROWS = (Q(89, 100), Q(3, 4))


def check_margins():
    for c, expected in zip(ROWS, (Q(4158, 7921), Q(1))):
        beta_sq = c**2 / 2
        fraction = min(1, 1 / beta_sq - 2)
        assert fraction == expected and fraction > Q(1, 2)
        assert beta_sq * fraction**2 > Q(8, 25)**2
        assert beta_sq > Q(1, 2)**2
        assert beta_sq * Q(501, 500)**2 < 2
        print(f"c = {c}, limiting guaranteed fraction of paired labels = {fraction}")
    assert 2 * 18**2 > 25**2

    def group_excess(a):
        return a * (1 - a**2) / (2 * a**2 - 1)

    b = group_excess(Q(19, 20))
    assert b == Q(741, 6440) and b < Q(3, 25)
    assert 2 * b**2 < Q(17, 100)**2
    half_free = Q(4, 25)
    assert half_free - Q(3, 25) > Q(1, 100)
    assert (2 * half_free - Q(17, 100)) / 2 > Q(1, 100)
    projected_excess = Q(115, 108) - Q(134, 135)
    assert projected_excess == Q(13, 180)
    assert 2 * max(Q(97, 2000), Q(97, 100000), projected_excess)**2 < Q(1, 9)**2
    assert half_free - Q(1, 9) > Q(1, 100)
    assert Q(97, 2000) < Q(1, 20) and half_free > 2 * Q(1, 20)
    b = group_excess(Q(1999, 2000))
    assert b == Q(7994001, 7984004000)
    assert 2 * max(b, Q(97, 100000))**2 < Q(1, 500)**2
    assert 2 * max(b, Q(97, 100000)) < Q(1, 400)
    assert Q(1, 400) + Q(1, 500) < half_free
    assert half_free > 2 * Q(1, 500) and half_free > Q(9, 100)
    assert 2 * half_free > Q(1, 5)

    p_two = 1 - Q(min(host["EIGHT_BLOCKS"]), 100)**2
    mean_factor = p_two * (1 + Q(96, 2000)) * Q(101, 100)
    assert p_two == Q(576, 625) and mean_factor < Q(122, 125)
    assert (1 - mean_factor) / 2 - Q(1, 100) > Q(1, 500)
    print(f"Reflected host container mean at most {mean_factor} times k")


def reflected_family(prime, c):
    """Use k = q and the largest even M in its ceiling interval."""
    k = prime
    size = 2 * (k**2 // c**2)
    assert (k - 1)**2 < c**2 * (size // 2) <= k**2
    length, marks = host["singer"](prime)
    host["positive_differences"](marks, length)
    left = next(x for x in marks if (x + 1) % length in marks)
    anchors = {left, (left + 1) % length}
    labels = sorted(anchors) + [x for x in marks if x not in anchors][:k-2]
    center = 3 * length - 1
    width = min(length, max(0, size - 2 * length))
    counts = [sum((x + shift) % length >= length - width for x in labels)
              for shift in range(length)]
    assert sum(counts) == k * width
    shift = max((s for s in range(length) if (left + s) % length != length - 1),
                key=counts.__getitem__)
    assert counts[shift] >= Q(k * width, length) - 1
    ruler = sorted((x + shift) % length for x in labels)
    pinned_low = {min(ruler), (left + shift) % length, (left + shift) % length + 1}
    movable = [b for b in ruler if center - b < size and b not in pinned_low]
    pinned_high, *free = movable
    fixed = [b for b in ruler if b not in movable] + [center - pinned_high]
    pairs = [(b, center - b) for b in free]
    assert len(pairs) >= Q(k * width, length) - 5
    sites = fixed + [x for pair in pairs for x in pair]
    assert len(set(sites)) == k + len(pairs) and min(sites) >= 0 and max(sites) < size
    return fixed, pairs


def check_sections():
    sections = unused_sites = 0
    examples = list(product((11, 13, 17), ROWS)) + [(23, ROWS[0])]
    for q, c in examples:
        fixed, pairs = reflected_family(q, c)
        assert pairs and any(x + 1 in fixed for x in fixed)
        if q == 23:
            assert fixed == [36, 45, 85, 172, 220, 224, 244, 251, 325, 326, 1330]
            assert [x for x, _ in pairs] == [342, 367, 389, 418, 456, 474, 486, 518, 529, 539, 544, 552]
            assert all(x + y == 1658 for x, y in pairs)
            assert 2 * (q**2 // c**2) == 1334
            assert 4**4 < 1334 < (5 * len(pairs))**2
            assert 2**len(pairs) * 18**q > 25**q
        for choices in product((0, 1), repeat=len(pairs)):
            points = fixed + [pair[i] for pair, i in zip(pairs, choices)]
            sums = Counter(x + y for x in points for y in points)
            assert len(sums) == q * (q + 1) // 2
            for pair, i in zip(pairs, choices):
                x = pair[1 - i]
                assert min(points) < x < max(points) and x not in points
                assert sum(sums[x + z] for z in points) <= 4
                unused_sites += 1
            sections += 1
    print(f"Exhaustive Singer sections = {sections}, unused-site counts = {unused_sites}")


def is_sidon(points, modulus=None):
    sums = [x + y for x, y in combinations_with_replacement(points, 2)]
    if modulus is not None:
        sums = [s % modulus for s in sums]
    return len(sums) == len(set(sums))


@cache
def small_templates(size, modulus=None):
    return tuple(points for n in range(size + 1) for points in combinations(range(size), n)
                 if is_sidon(points, modulus))


def check_cyclic_hits():
    """Compare actual distinct-hit tails with (1), including coincident residues."""
    size = 10
    n = size // 2
    binomial = [comb(n, j) for j in range(n + 1)]
    cases = repeated_pairs = 0
    for v in range(2, 14):
        pairs = [(x % v, (size - 1 - x) % v) for x in range(n)]
        outcomes = [set(section) for section in product(*pairs)]
        for template in small_templates(v, v):
            p = set(template)
            dual = [pair for pair in pairs if all(x in p for x in pair)]
            erased = {x for pair in dual for x in pair}
            assert len(erased) <= 2
            repeated_pairs += len(dual) > 1
            outside = sorted(set(range(v)) - p)
            for extra in ([], outside[:1], outside[-2:]):
                container = p | set(extra)
                excess = len(container) - len(p)
                hist = Counter(len(chosen & container) for chosen in outcomes)
                for target in range(n + 1):
                    lower = max(0, target - len(erased) - excess)
                    assert sum(count for h, count in hist.items() if h >= target) <= sum(binomial[lower:])
                if v >= size:
                    double_hits = sum(a in container and b in container for a, b in pairs)
                    assert double_hits <= 1 + excess
                cases += 1
    assert repeated_pairs > 0
    print(f"Cyclic container tails = {cases}, certificates with repeated residue pairs = {repeated_pairs}")


def check_index_sums():
    projected = nonunit_two_sums = digit = 0
    for v in range(2, 12):
        for step in range(v):
            order = v // gcd(step, v)
            for length in range(1, order + 1):
                for template in small_templates(length):
                    counts = Counter(step * (i + j) % v
                                     for i, j in combinations_with_replacement(template, 2))
                    assert max(counts.values(), default=0) <= 2
                    nonunit_two_sums += gcd(step, v) > 1 and 2 in counts.values()
                    projected += 1
    assert nonunit_two_sums > 0
    for base, template in product(range(3, 8), small_templates(8)):
        pairs_by_sum = defaultdict(set)
        for i, j in combinations_with_replacement(template, 2):
            for digit_sum in (0, 1, 2):
                pairs_by_sum[base * (i + j) + digit_sum].add((i, j))
        assert all(len(pairs) == 1 for pairs in pairs_by_sum.values())
        digit += 1
    print(f"Projected certificates = {projected}, nonunit two-sum cases = {nonunit_two_sums}, digit certificates = {digit}")


def check_freiman_labels():
    """Check (A5) on a repeated-fibre map into the noncyclic group Z/4 × Z/2."""
    labels = {(3 * j + digit): (j % 4, digit) for j in range(8) for digit in (0, 1)}
    group = sorted(set(labels.values()))

    def add(a, b):
        return ((a[0] + b[0]) % 4, (a[1] + b[1]) % 2)

    by_sum = defaultdict(list)
    for x, y in combinations_with_replacement(labels, 2):
        by_sum[x + y].append((labels[x], labels[y]))
    assert all(len({add(a, b) for a, b in pairs}) == 1 for pairs in by_sum.values())

    cases = repeated = 0
    for size in range(len(group) + 1):
        for template in combinations(group, size):
            sums = [add(a, b) for a, b in combinations_with_replacement(template, 2)]
            if len(sums) != len(set(sums)):
                continue
            for pairs in by_sum.values():
                dual = [pair for pair in pairs if all(x in template for x in pair)]
                assert len({x for pair in dual for x in pair}) <= 2
                repeated += len(dual) > 1
                cases += 1
    assert repeated > 0
    print(f"Freiman sum and template cases = {cases}, repeated label pairs = {repeated}")


def check_block_systems():
    """Test every partition in an aligned placement and a rounded, multicolumn placement."""
    systems = admissible = common_sums = 0
    for size in (8, 18):
        starts = [(i * size + 7) // 8 for i in range(9)]
        shifts = {b - a for a, b in combinations(starts[:8], 2)}
        for pattern in partitions(tuple(range(8))):
            fibres = []
            for i, part in enumerate(pattern):
                columns = (0,) if size == 8 else ((0, 2) if i == 0 else (i % 3,))
                for column in columns:
                    sites = [starts[b] + column for b in part if starts[b] + column < starts[b + 1]]
                    if sites:
                        fibres.append(sites)
            systems += 1
            if not all(is_sidon(section) for section in product(*fibres)):
                continue
            admissible += 1
            owner = {x: i for i, fibre in enumerate(fibres) for x in fibre}
            sums = defaultdict(list)
            for x, y in combinations(sorted(owner), 2):
                sums[x + y].append((x, y))
            for records in sums.values():
                internal = [y - x for x, y in records if owner[x] == owner[y]]
                assert len(set(internal)) == len(internal) and set(internal) <= shifts
                cross = [{owner[x], owner[y]} for x, y in records if owner[x] != owner[y]]
                assert all(first & second for first, second in combinations(cross, 2))
                assert len(cross) <= 2 * max(map(len, fibres))
                common_sums += bool(internal) and len(cross) >= 2
    assert systems == 2 * 4140 and common_sums > 0
    print(f"Block placements = {systems}, transversal-Sidon = {admissible}, sums with both kinds of pairs = {common_sums}")


def check_host_hits():
    """Compare the exact hit-count polynomial with enumeration of retained sites."""
    cases = clipped = 0
    for size in (8, 10, 14):
        deletion = [host["EIGHT_BLOCKS"][8 * x // size] for x in range(size)]
        for start, length in ((0, 3), (1, 4), (3, 3)):
            for center in range(2 * (start + length - 1) + 1, 2 * size + 1):
                fibres = [[y for y in (x, center - x) if y < size]
                          for x in range(start, start + length)]
                sites = [x for fibre in fibres for x in fibre]
                assert len(sites) == len(set(sites))
                polynomial = [1]
                for fibre in fibres:
                    total = 100**len(fibre)
                    miss = prod(deletion[x] for x in fibre)
                    assert (total - miss) * 625 <= total * 576
                    following = [0] * (len(polynomial) + 1)
                    for count, weight in enumerate(polynomial):
                        following[count] += miss * weight
                        following[count + 1] += (total - miss) * weight
                    polynomial = following
                direct = [0] * (len(fibres) + 1)
                for bits in product((0, 1), repeat=len(sites)):
                    retained = {x for x, bit in zip(sites, bits) if bit}
                    weight = prod(100 - deletion[x] if x in retained else deletion[x] for x in sites)
                    direct[sum(bool(retained.intersection(fibre)) for fibre in fibres)] += weight
                assert direct == polynomial and sum(direct) == 100**len(sites)
                cases += 1
                clipped += len({len(fibre) for fibre in fibres}) == 2
    assert clipped > 0
    print(f"Exact reflected-host distributions = {cases}, partially clipped = {clipped}")


if __name__ == "__main__":
    check_margins()
    check_sections()
    check_cyclic_hits()
    check_index_sums()
    check_freiman_labels()
    check_block_systems()
    check_host_hits()
