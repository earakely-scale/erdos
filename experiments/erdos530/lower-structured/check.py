"""Exact checks for the four-class extraction bound. Run with Python 3."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path
from runpy import run_path


def is_sidon(points, modulus=None):
    sums = [a + b for a, b in combinations_with_replacement(points, 2)]
    if modulus is not None:
        sums = [value % modulus for value in sums]
    return len(set(sums)) == len(sums)


def choose_triple(rows):
    for a, b in combinations(rows, 2):
        if a % 3 == b % 3:
            c = next(c for c in rows if c % 3 != a % 3)
            return tuple(sorted((a, b, c)))
    raise ValueError("Four rows must include a pair equal modulo three.")


def row_map(rows, h):
    return {
        r + 9 * t: i + len(rows) * t
        for i, r in enumerate(rows)
        for t in range(h)
    }


def preserves_sums(rows, h):
    mapping = row_map(rows, h)
    target = len(rows) * h
    assert set(mapping.values()) == set(range(target))
    sum_images = {}
    for a, b in combinations_with_replacement(mapping, 2):
        source_sum = (a + b) % (9 * h)
        target_sum = (mapping[a] + mapping[b]) % target
        if sum_images.setdefault(source_sum, target_sum) != target_sum:
            return False
    return True


def check_patterns():
    counts = Counter()
    triples = set()
    for rows in combinations(range(9), 4):
        candidates = {t for t in combinations(rows, 3) if is_sidon(t, 9)}
        assert choose_triple(rows) in candidates
        counts[len(candidates)] += 1
        triples.update(candidates)
    assert sum(counts.values()) == comb(9, 4) == 126
    assert counts == {2: 81, 3: 18, 4: 27}
    assert len(triples) == 54
    for triple in triples:
        for h in range(1, 9):
            assert preserves_sums(triple, h), (triple, h)
    # This ordering of non-Sidon rows breaks 0 + 2 = 1 + 1.
    assert not preserves_sums((0, 2, 1), 2)
    print("126 four-class patterns; Sidon triple counts:", sorted(counts.items()))
    print("All sum equalities preserved on 54 Sidon triples for h = 1,...,8.")


def check_constants():
    rows_used, row_count = 3, 9
    eta = Fraction(1, 30)
    min_target_density = 1 - eta * Fraction(row_count, rows_used)
    coefficient = min_target_density / 2
    assert coefficient == Fraction(9, 20)
    margin = coefficient - Fraction(1, 16)
    assert margin > 0 and margin**2 > Fraction(4, 27)
    # At least two representatives per occupied label in the original set.
    assert Fraction(1, 20) / 2 == eta * Fraction(3, 4)
    # One representative, d/N = 1/10 and h/N tending to 1/4.
    relative_loss = Fraction(1, 10) / (3 * Fraction(1, 4))
    limit_squared = Fraction(3, 4) * (1 - relative_loss)**2
    assert limit_squared - Fraction(3, 4)**2 == Fraction(1, 1200)
    # Bracket the endpoint eta where (1 - 3 eta)/2 equals Park's constant.
    low, high = Fraction(767, 10000), Fraction(768, 10000)
    assert 0 < (1 - 3 * high) / 2 < (1 - 3 * low) / 2
    assert ((1 - 3 * high) / 2)**2 < Fraction(4, 27) < ((1 - 3 * low) / 2)**2
    density = Fraction(4, 9)
    assert density * (1 - density) == Fraction(20, 81)
    assert Fraction(1, 6) < density**2 < Fraction(1, 3)
    print(f"At eta={eta}, original-set coefficient={coefficient}.")
    print(f"(9/20 - 1/16)^2 - 4/27 = {margin**2 - Fraction(4, 27)}.")
    print(f"The endpoint for positive gain lies between {low} and {high}.")
    print(f"At 10% replacements, limiting coefficient squared = {limit_squared}.")


def check_lift(original, holes, replacements, rows, h, template, coefficient):
    m, target = 9 * h, 3 * h
    kept = {a for a in original if a % m not in holes}
    perturbed = kept | replacements
    assert len(perturbed) == len(original)
    assert len(original - perturbed) == len(replacements)
    representatives = {a % m: a for a in sorted(kept)}
    assert {x % m for x in original} - representatives.keys() == holes
    mapping = row_map(choose_triple(rows), h)
    inverse = {label: x for x, label in mapping.items() if x in representatives}
    assert len(inverse) == target - len(holes)

    total = 0
    witness = []
    for shift in range(target):
        translate = {(b + shift) % target for b in template}
        trace = [inverse[y] for y in translate if y in inverse]
        total += len(trace)
        if len(trace) > len(witness):
            witness = trace
    assert total == len(inverse) * len(template)
    assert len(witness) * target >= total
    assert is_sidon(witness, m)
    lifted = sorted(representatives[x] for x in witness)
    assert set(lifted) <= perturbed and is_sidon(lifted)
    assert len(lifted)**2 >= coefficient**2 * len(perturbed)
    print(f"m={m}, N={len(original)}, replacements={len(replacements)}, "
          f"missing labels={len(holes)}")
    print(f"Mean trace={Fraction(total, target)}, largest trace={len(lifted)}")
    print("Checked integer Sidon witness:", lifted)


def check_perturbed_examples():
    q = 19
    h = (q**2 - 1) // 3
    m = 9 * h
    rows = (0, 1, 2, 4)
    full = {r + 9 * t for r in rows for t in range(h)}
    for order in (2, 3, 4, 5):
        assert h % order == 0
        assert {(x + m // order) % m for x in full} == full

    # Reuse the accepted construction and check the template independently.
    source = Path(__file__).resolve().parents[1] / "bh" / "check.py"
    bose_chowla = run_path(str(source))["bose_chowla"]
    target, template = bose_chowla(q, 2)
    assert target == 3 * h and len(template) == q and is_sidon(template, target)

    # Part (a). Move the third representative from each future hole to a
    # neighbouring row, giving those holes two representatives apiece.
    holes = {1 + 9 * ((37 * i) % h) for i in range(m // 30)}
    original = {x + j * m for x in full for j in range(3)}
    original.difference_update(x + 2 * m for x in holes)
    original.update((x - 1) + 3 * m for x in holes)
    counts = Counter(x % m for x in original)
    assert len(original) == 4 * (q**2 - 1) and set(counts) == full
    assert min(counts.values()) == 2
    replacements = {8 - (j + 1) * m for j in range(len(original) // 20)}
    check_lift(original, holes, replacements, rows, h, template, Fraction(9, 20))

    # Part (b). Use four distant progressions and nonintegral replacements.
    offsets = {0: 13, 1: -700, 2: 9000, 4: 0}
    original = {x + offsets[x % 9] * m for x in full}
    size = len(original)
    assert size == 4 * h
    holes = {1 + 9 * ((37 * i) % h) for i in range(size // 10)}
    replacements = {Fraction(2 * j + 1, 2) for j in range(size // 10)}
    check_lift(original, holes, replacements, rows, h, template, Fraction(3, 4))


if __name__ == "__main__":
    check_constants()
    check_patterns()
    check_perturbed_examples()
