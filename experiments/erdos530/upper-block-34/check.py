"""Verify the joint difference-packing certificates using exact rational arithmetic."""

import csv
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upper-fibre-dichotomy"))
sys.path.insert(0, str(HERE.parent / "upper-conditional"))
from blocks import directions, dot, is_sidon, multiply, positive_definite, weights
from margins import DELETION, solve, sum_matrix

EXCEPTION = ((0, 3), (1, 4, 5), (2,), (6,), (7,))
REPLACEMENT = (11, 7, 12, 13, 10)
CLIQUE = ("AB", "AC", "BA", "BB", "BD", "BE", "CB")
WORST = ((0, 4), (1, 5), (2,), (3,), (6,), (7,))
HALF_UNIT = Fraction(1, 2 * 10**10)


def pattern_name(pattern):
    return "|".join("".join(map(str, part)) for part in pattern)


def shift_types(pattern, starts=tuple(range(8))):
    """Encode signed differences of block starts. Equal masks are interchangeable."""
    radius = max(starts) - min(starts)
    return {
        chr(65 + i) + chr(65 + j): sum(1 << (s + radius)
                                      for s in {starts[a] - starts[b] for a in p for b in q})
        for i, p in enumerate(pattern) for j, q in enumerate(pattern)
    }


def demands(shifts, vector):
    counts = Counter()
    for (a, b), mask in shifts.items():
        counts[mask] += vector[ord(a) - 65] * vector[ord(b) - 65]
    return counts


def shift_load(counts):
    return max(sum(n for mask, n in counts.items() if mask & (1 << s)) for s in range(15))


def read_certificates():
    records = defaultdict(lambda: defaultdict(list))
    with (HERE / "certificates.csv").open(newline="") as f:
        for row in csv.DictReader(f):
            mass = Fraction(row["weight"])
            assert mass > 0
            records[row["partition"]][row["certificate"]].append((mass, row["type_pairs"].split()))
    return records


def packing_cover(shifts, terms):
    """Total mass and marginal cover of a list of disjoint packings."""
    total = Fraction(0)
    cover = Counter()
    for weight, pairs in terms:
        used = 0
        for pair in pairs:
            mask = shifts[pair]
            assert used & mask == 0, pairs
            used |= mask
            cover[mask] += weight
        total += weight
    assert total > 0
    return total, cover


def max_packed_weight(prices):
    """Maximum total price of pairwise disjoint masks."""
    containing = {
        1 << j: [(mask, value) for mask, value in prices.items() if mask & (1 << j)]
        for j in range(15)
    }

    @cache
    def best(available):
        if not available:
            return 0
        bit = available & -available
        value = best(available ^ bit)
        for mask, cost in containing[bit]:
            if available & mask == mask:
                value = max(value, cost + best(available ^ mask))
        return value

    return best((1 << 15) - 1)


def optimum_bounds(pattern, shifts, vector, packing, functional):
    w = weights(pattern, DELETION)
    demand = demands(shifts, vector)
    total, cover = packing_cover(shifts, packing)
    # At this scale, dropping some uses of each mask gives the exact marginals.
    capacity = max(total * n / cover[mask] for mask, n in demand.items())
    lower = dot(w, vector)**2 / capacity
    for s in range(15):
        assert dot(vector, multiply(sum_matrix(pattern, s), vector)) <= 2 * capacity

    prices = Counter()
    for weight, pairs in functional:
        for pair in pairs:
            mask = shifts[pair]
            assert mask not in prices and weight.denominator == 1
            prices[mask] = weight.numerator
    budget = max_packed_weight(prices)
    assert budget > 0
    names = [chr(65 + i) for i in range(len(pattern))]
    matrix = [[Fraction(prices[shifts[a+b]] + prices[shifts[b+a]], 2 * budget)
               for b in names] for a in names]
    assert positive_definite(matrix)
    dual_vector = solve(matrix, w)
    assert multiply(matrix, dual_vector) == w
    return lower, dot(w, dual_vector)


def verify_profiles():
    published = directions()
    records = read_certificates()
    with (HERE / "optima.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    by_name = {row["partition"]: row for row in rows}
    assert len(rows) == len(by_name) == len(published) == 34
    assert set(records) == set(by_name) == {pattern_name(p) for p in published}
    excluded = []
    print(f'{"Partition":22} {"Published profile":18} Maximum w·α')
    for pattern, old in published.items():
        name = pattern_name(pattern)
        shifts = shift_types(pattern)
        terms = records[name]
        expected = {"published", "lower", "upper"}
        if pattern == EXCEPTION:
            expected.add("replacement")
            expected.update(f"rounded-{r}" for r in range(1, 7))
        assert set(terms) == expected
        w = weights(pattern, DELETION)
        old_demand = demands(shifts, old)
        load = shift_load(old_demand)
        assert 4 * dot(w, old)**2 > 9 * load
        total, cover = packing_cover(shifts, terms["published"])
        assert cover == old_demand
        if pattern == EXCEPTION:
            clique = [shifts[pair] for pair in CLIQUE]
            assert len(set(clique)) == 7 and all(a & b for a, b in combinations(clique, 2))
            assert sum(old_demand[k] for k in clique) == total == 106 > load == 100
            excluded.append(name)
            total, cover = packing_cover(shifts, terms["replacement"])
            assert cover == demands(shifts, REPLACEMENT)
            assert total == shift_load(cover) == 583
            assert 4 * dot(w, REPLACEMENT)**2 > 9 * total
            assert max(dot(REPLACEMENT, multiply(sum_matrix(pattern, s), REPLACEMENT))
                       for s in range(15)) == 724 <= 2 * total
            for r in range(1, 7):
                starts = tuple(16*b + (b*r+7)//8 for b in range(8))
                rounded = shift_types(pattern, starts)
                mass, cover = packing_cover(rounded, terms[f"rounded-{r}"])
                assert mass == load and cover == demands(rounded, old)
            verdict = "excluded"
        else:
            assert total == load
            verdict = "not excluded"

        row = by_name[name]
        v = tuple(map(int, row["direction"].split()))
        assert len(v) == len(pattern) and min(v) > 0
        lower, upper = optimum_bounds(pattern, shifts, v, terms["lower"], terms["upper"])
        rounded = Fraction(row["rounded_optimum"])
        assert (rounded - HALF_UNIT)**2 < lower <= upper < (rounded + HALF_UNIT)**2, name
        assert lower > Fraction(9, 4)
        if pattern == WORST:
            assert lower == upper == Fraction(57975781, 25000000)
        print(f'{name:22} {verdict:18} {row["rounded_optimum"]}')
    assert excluded == [pattern_name(EXCEPTION)]
    print("Published profiles feasible: 33/34. Partition optima above 3/2: 34/34.")
    print("Rounded starts: the exceptional published profile fits for M mod 8 = 1 through 6.")


def verify_small_systems():
    """Compare the charging proof to all four-fibre systems in three columns."""
    valid = rejected = conflicts = 0
    for pattern in (EXCEPTION, WORST):
        length = 3
        shifts = shift_types(pattern)
        clique = {shifts[pair] for pair in CLIQUE} if pattern == EXCEPTION else {
            mask for mask in shifts.values() if mask & (1 << 7)
        }
        options = [(chr(65+i), x, tuple(x+b*length for b in part))
                   for i, part in enumerate(pattern) for x in range(length)]
        for family in combinations(options, 4):
            if any(not is_sidon(section) for section in product(*(f[2] for f in family))):
                rejected += 1
                continue
            valid += 1
            pairs = defaultdict(list)
            for i, (a, x, _) in enumerate(family):
                for j, (b, y, _) in enumerate(family):
                    if i != j:
                        pairs[x-y].append((i, j, shifts[a+b]))
            shared = Counter()
            ref = [f[2][0] for f in family]
            for group in pairs.values():
                for (i, j, m), (k, h, t) in combinations(group, 2):
                    if not m & t:
                        continue
                    assert {i, j} & {k, h}
                    delta = ref[i] - ref[j] - ref[k] + ref[h]
                    assert delta % length == 0 and abs(delta // length) <= 14
                    shared[delta // length] += 1
            assert all(count <= 6 * len(family) for count in shared.values())
            conflicts += shared.total()
            diag = sum(shifts[a+a] in clique for a, _, _ in family)
            for u in (1, 2, 3):
                via_pairs = u * diag + sum(max(u-abs(g), 0) * sum(m in clique for _, _, m in group)
                                           for g, group in pairs.items())
                via_windows = 0
                for z in range(1-u, length):
                    inside = [a for a, x, _ in family if z <= x < z+u]
                    via_windows += sum(shifts[a+b] in clique for a in inside for b in inside)
                assert via_pairs == via_windows <= u*u + u*(diag + shared.total())
    assert valid and rejected and conflicts
    print(f"Four-fibre systems: {valid} valid, {rejected} rejected, {conflicts} shared-fibre conflicts.")


if __name__ == "__main__":
    verify_profiles()
    verify_small_systems()
