"""Exact checks for cyclic reflections, their sections and the eight-block host."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
from runpy import run_path


PROBLEM = Path(__file__).resolve().parent.parent
HOST = run_path(str(PROBLEM / "upper-hosts" / "check.py"))
ROWS = (Q(89, 100), Q(3, 4))


def check_constants():
    for c, expected in zip(ROWS, ((Q(4158, 7921), Q(0)), (Q(13, 18), Q(5, 18)))):
        beta_squared = c**2 / 2
        ratio = 1 / beta_squared
        width = min(ratio - 2, (ratio - 1) / 2)
        binary, ternary = min(width, 2 - width), max(0, width - 1)
        assert (binary, ternary) == expected
        assert binary > Q(1, 2) and 2 * 18**2 > 25**2
        assert beta_squared * binary**2 > Q(13, 40)**2
        assert beta_squared > Q(1, 2)**2
        print(f"c={c}: binary fraction {binary}, ternary fraction {ternary}")

    half_binary = Q(13, 80)
    assert half_binary > Q(4, 25)          # window edits
    assert half_binary - Q(3, 25) > Q(1, 100)  # small cyclic periods
    assert (2 * half_binary - Q(17, 100)) / 2 > Q(1, 100)  # large periods
    assert half_binary - Q(1, 9) > Q(1, 100)  # projected progressions
    assert half_binary - Q(1, 20) > Q(1, 20)  # digits
    assert half_binary - Q(1, 400) > Q(1, 500)  # group and box maps
    assert half_binary > Q(9, 100) and 2 * half_binary > Q(1, 5)
    assert half_binary / 2 - Q(97, 2000) - Q(1, 100) > Q(1, 50)

    deletion = Q(min(HOST["EIGHT_BLOCKS"]), 100)
    assert deletion == Q(7, 25) and sum(HOST["EIGHT_BLOCKS"]) == 400
    for capacity, deficit, cap in ((2, Q(1, 2000), Q(101, 100)),
                                    (3, Q(1, 100000), Q(1001, 1000))):
        mean = (1 - deletion**capacity) * (1 + 96 * deficit) * cap
        slack = (1 - mean) / 2 - Q(1, 100)
        assert slack > Q(1, 100000)
        print(f"capacity={capacity}: mean/k <= {mean}, slack/m >= {slack}")


def reflected_fibres(size, period, start, phase, labels):
    """The first site is the lower mark. Further sites are clipped modular images."""
    return [(b, *range(start + (phase - b) % period, size, period)) for b in labels]


def choose_translation(labels, period, buckets, adjacent):
    """Balance the three residue intervals and keep two consecutive lower marks."""
    counts = []
    for shift in range(period):
        marks = [(x + shift) % period for x in labels]
        counts.append(tuple(sum(x in bucket for x in marks) for bucket in buckets))
    k = len(labels)
    for bucket, values in zip(buckets, zip(*counts)):
        width = len(bucket)
        assert sum(values) == k * width
        assert sum(x*x for x in values) <= k * width + width * (width - 1)
    errors = [max(abs(period * n - k * len(bucket)) for n, bucket in zip(row, buckets))
              for row in counts]
    return min((t for t in range(period) if (adjacent + t) % period != period - 1),
               key=errors.__getitem__)


def pinned_family(size, period, labels):
    start = max(2 * period, (size + period + 1) // 2)
    width = size - start
    assert 0 < width < 2 * period
    lo, hi = max(0, width - period), min(width, period)
    phase = (lo + hi - 1) // 2
    intervals = (range(lo, phase + 1), range(phase + 1, hi), range(lo))
    buckets = [{(phase - r) % period for r in interval} for interval in intervals]
    adjacent = next(b for b in labels if (b + 1) % period in labels)
    shift = choose_translation(labels, period, buckets, adjacent)
    anchors = {(adjacent + shift) % period, (adjacent + shift + 1) % period}
    ruler = sorted((b + shift) % period for b in labels)
    fibres = reflected_fibres(size, period, start, phase, ruler)
    colors = Counter(b + u for b, u in (f for f in fibres if len(f) == 2))
    for i, bucket in enumerate(buckets[:2]):
        assert colors[start + phase + i * period] == len(set(ruler) & bucket)
    assert sum(len(f) == 3 for f in fibres) == len(set(ruler) & buckets[2])
    anchors.add(ruler[0])
    candidates = [f for f in fibres if len(f) >= 2 and f[0] not in anchors]
    top = max(candidates, key=lambda f: f[-1], default=None)
    pinned = []
    for f in fibres:
        if f[0] in anchors:
            pinned.append((f[0],))
        elif f == top:
            pinned.append((f[-1],))
        else:
            pinned.append(f)
    return pinned


def check_compatible_sums(fibres):
    """A collision can occur in a section exactly when its sites can coexist."""
    owner = {x: j for j, fibre in enumerate(fibres) for x in fibre}
    assert len(owner) == sum(map(len, fibres))
    sums = defaultdict(list)
    for x, y in combinations_with_replacement(owner, 2):
        if x == y or owner[x] != owner[y]:
            sums[x + y].append((x, y))
    collisions = 0
    for bucket in sums.values():
        for (a, b), (c, d) in combinations(bucket, 2):
            sites = {a, b, c, d}
            assert len({owner[x] for x in sites}) < len(sites)
            collisions += 1
    return collisions


def check_direct_sections(fibres):
    sections = unused = 0
    for section in product(*fibres):
        sums = Counter(x + y for x in section for y in section)
        assert len(sums) == len(section) * (len(section) + 1) // 2
        assert any(x + 1 in section for x in section)
        for chosen, fibre in zip(section, fibres):
            for x in fibre:
                if x != chosen:
                    assert min(section) < x < max(section)
                    assert sum(sums[x + z] for z in section) <= 4
                    unused += 1
        sections += 1
    assert sections == prod(map(len, fibres))
    return sections, unused


def folded_patterns(fibres, center, length_cap):
    """Return the possible folded rulers with all physical choices for each mark."""
    rows = []
    for fibre in fibres:
        options = defaultdict(list)
        for x in fibre:
            if x <= center and 2 * x != center:
                options[min(x, center - x)].append(x)
        if not options:
            return
        rows.append(options)
    rows.sort(key=len)

    def extend(index, chosen, sums, choices):
        if index == len(rows):
            yield chosen, choices
            return
        for z, physical in rows[index].items():
            if z in chosen:
                continue
            following = chosen + [z]
            if max(following) - min(following) >= length_cap:
                continue
            new_sums = {z + y for y in following}
            if sums.isdisjoint(new_sums):
                yield from extend(index + 1, following, sums | new_sums, choices + [physical])

    yield from extend(0, [], set(), [])


def admits_template(marks, center, size, length_cap):
    """At k=24 one extra mark suffices for the required density at every allowed length."""
    k = len(marks)
    lo, hi = min(marks), max(marks)
    if 1999**2 * (hi - lo + 1) <= (2000 * k)**2:
        return True
    assert 1999**2 * length_cap <= (2000 * (k + 1))**2
    sums = {x + y for x, y in combinations_with_replacement(marks, 2)}
    first = max(0, hi - length_cap + 1)
    last = min(size - 1, (center - 1) // 2, lo + length_cap - 1)
    for z in range(first, last + 1):
        if z not in marks and 2*z not in sums and all(z + y not in sums for y in marks):
            return True
    return False


def check_finite_centers(fibres, size, c):
    k = len(fibres)
    assert size < 100**2  # Every site of a successful seed must hit a distinct label.
    length_cap = (101 * k)**2 // 10000
    positive = {}
    carried = set()
    for h in range(1, 2 * size + 1):
        for marks, choices in folded_patterns(fibres, h, length_cap):
            positive[h] = positive.get(h, 0) + prod(map(len, choices))
            if admits_template(marks, h, size, length_cap):
                carried.update(tuple(sorted(section)) for section in product(*choices))
    expected = ({1832: 128, 1973: 1, 1979: 1, 2001: 1} if c == ROWS[0] else
                {2227: 32768, 2604: 1, 2623: 1, 2629: 1})
    assert positive == expected
    assert len(carried) == (128 if c == ROWS[0] else 32768)
    outside = prod(map(len, fibres)) - len(carried)
    assert outside * 18**k > 25**k
    deletion = [Q(d, 100) for d in HOST["EIGHT_BLOCKS"]]
    hit_all = prod(1 - prod(deletion[8 * x // size] for x in f) for f in fibres)
    lower = 16 if c == ROWS[0] else 2064
    assert lower < 10**6 * hit_all < lower + 1
    print(f"Singer M={size}: exactly {outside} sections outside all one-center descriptions, "
          f"probability of retaining a section between {lower} and {lower+1} per million")


def check_fold_by_enumeration():
    fibres = [(1, 12), (3, 10, 17), (4, 9), (8,)]
    counts = set()
    for h in range(1, 37):
        for cap in (6, 9, 16):
            count = 0
            for section in product(*fibres):
                folded = [min(x, h - x) for x in section]
                if min(folded) < 0 or 2 * max(folded) >= h or max(folded) - min(folded) >= cap:
                    continue
                sums = {a + b for a, b in combinations_with_replacement(folded, 2)}
                count += len(sums) == comb(len(fibres) + 1, 2)
            computed = sum(prod(map(len, options)) for _, options in folded_patterns(fibres, h, cap))
            assert computed == count
            counts.add(count)
    assert 0 in counts and max(counts) > 1


def check_constructions():
    total = direct = unused = collisions = 0
    for name in ("singer", "bose", "ruzsa"):
        for prime in (7, 11, 13, 23):
            period, labels = HOST[name](prime)
            k = len(labels)
            differences = {(a - b) % period for a in labels for b in labels if a != b}
            assert len(differences) == k * (k - 1) and 1 in differences
            for c in ROWS:
                size = 2 * (k*k // c**2)
                assert (k - 1)**2 < c**2 * (size // 2) <= k*k
                fibres = pinned_family(size, period, labels)
                total += prod(map(len, fibres))
                collisions += check_compatible_sums(fibres)
                if prime <= 13 or (name == "singer" and prime == 23 and c == ROWS[0]):
                    n, u = check_direct_sections(fibres)
                    direct += n
                    unused += u
                if prime == 23:
                    colors = Counter(sum(f) for f in fibres if len(f) == 2)
                    assert len(colors) == 2
                    ternary = sum(len(f) == 3 for f in fibres)
                    print(f"{name} p={prime}, c={c}: M={size}, binary colors "
                          f"{dict(sorted(colors.items()))}, ternary={ternary}")
                    if name == "singer":
                        expected = {1279: 7, 1832: 5} if c == ROWS[0] else {1674: 7, 2227: 6}
                        assert colors == expected and ternary == (0 if c == ROWS[0] else 7)
                        assert 4**4 < size < (5 * sum(colors.values()))**2
                        assert prod(map(len, fibres)) * 18**k > 25**k
                        check_finite_centers(fibres, size, c)
    assert collisions > 0 and unused > 0
    print(f"24 rulers: {total} sections checked by compatible pairs, "
          f"{collisions} incompatible equal sums, {direct} direct sections, {unused} unused sites")


@cache
def sidon_templates(length):
    templates = []
    for n in range(length + 1):
        for labels in combinations(range(length), n):
            sums = [a + b for a, b in combinations_with_replacement(labels, 2)]
            if len(set(sums)) == len(sums):
                templates.append(labels)
    return templates


def check_one_center():
    """Test the integer sums and nonzero differences used to erase at most six labels."""
    size = 20
    physical = {11: ((1, 10), (3, 8), (4, 7)), 16: ((0, 16), (2, 14), (5, 11))}
    cases = 0
    orientations = set()
    for base in range(size):
        for length in range(1, min(7, size - base) + 1):
            for center in range(2 * (base + length - 1) + 1, 2 * size + 1):
                decode = {}
                for label in range(length):
                    low = base + label
                    decode[low] = (label, 0)
                    if center - low < size:
                        decode[center - low] = (label, 1)
                for source_sum, pairs in physical.items():
                    if source_sum == center:
                        continue
                    for template in sidon_templates(length):
                        erased = set()
                        for i, j in combinations_with_replacement(template, 2):
                            if i + j in (source_sum - 2*base, 2*center - source_sum - 2*base):
                                erased.update((i, j))
                            if abs(i - j) == abs(source_sum - center):
                                erased.update((i, j))
                        assert len(erased) <= 6
                        for x, y in pairs:
                            if x in decode and y in decode:
                                (i, arm), (j, other) = decode[x], decode[y]
                                if i in template and j in template:
                                    assert i != j and {i, j} <= erased
                                    orientations.add(arm + other)
                        cases += 1
    assert orientations == {0, 1, 2}
    print(f"One-center erasure tests: {cases}, all three arm combinations")


def check_host_distribution(size, fibres):
    sites = [x for f in fibres for x in f]
    assert len(set(sites)) == len(sites)
    deletion = {x: HOST["EIGHT_BLOCKS"][8 * x // size] for x in sites}
    polynomial = [1]
    for f in fibres:
        denominator = 100**len(f)
        miss = prod(deletion[x] for x in f)
        assert Q(denominator - miss, denominator) <= 1 - Q(7, 25)**len(f)
        next_poly = [0] * (len(polynomial) + 1)
        for j, value in enumerate(polynomial):
            next_poly[j] += value * miss
            next_poly[j + 1] += value * (denominator - miss)
        polynomial = next_poly
    direct = [0] * len(polynomial)
    for mask in range(1 << len(sites)):
        kept = {x for i, x in enumerate(sites) if mask >> i & 1}
        probability = prod(100 - deletion[x] if x in kept else deletion[x] for x in sites)
        direct[sum(not kept.isdisjoint(f) for f in fibres)] += probability
    assert direct == polynomial and sum(direct) == 100**len(sites)


def check_host():
    cases = ternary = 0
    for period in (3, 4, 5):
        for size in range(2 * period + 1, 4 * period + 1):
            start = max(2 * period, (size + period + 1) // 2)
            for phase in range(period):
                fibres = reflected_fibres(size, period, start, phase, (0, 1, 2))
                check_host_distribution(size, fibres)
                cases += 1
                ternary += any(len(f) == 3 for f in fibres)
    assert 0 < ternary < cases
    print(f"Exact eight-block hit distributions: {cases}, including {ternary} with ternary fibres")


def check_products():
    labels = (0, 1, 3)
    period = 7
    cases = rectangles = fixed_height = 0
    for offsets in ((0, 1, 3, 7), (0, 1, 2)):
        sites = [(b, j) for b in labels for j in offsets]
        for n in range(len(sites) + 1):
            for chosen in combinations(sites, n):
                points = [b + period * j for b, j in chosen]
                sums = {a + b for a, b in combinations_with_replacement(points, 2)}
                sidon = len(sums) == comb(n + 1, 2)
                rows = [{j for x, j in chosen if x == b} for b in labels]
                has_rectangle = any(len(r & s) >= 2 for r, s in combinations(rows, 2))
                if has_rectangle:
                    assert not sidon
                    rectangles += 1
                else:
                    assert sum(comb(len(r), 2) for r in rows) <= comb(len(offsets), 2)
                    assert n * (n - len(labels)) <= len(labels) * len(offsets) * (len(offsets)-1)
                if sidon and offsets == (0, 1, 2):
                    assert n - sum(bool(r) for r in rows) <= 2
                    fixed_height += 1
                cases += 1
    assert rectangles and fixed_height
    print(f"Product subsets: {cases}, with a rectangle {rectangles}, three-layer Sidon sets {fixed_height}")


if __name__ == "__main__":
    check_constants()
    check_fold_by_enumeration()
    check_constructions()
    check_one_center()
    check_host()
    check_products()
