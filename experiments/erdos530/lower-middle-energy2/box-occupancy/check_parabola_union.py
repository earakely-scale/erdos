"""Exact finite-field checks for vacancies and full translated parabolas."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod


def field_tables(q):
    """Addition, subtraction and multiplication, with extension-field labels at q=4."""
    field = range(q)
    if q == 4:
        # 0, 1, t, t+1 with t²=t+1. The three nonzero labels are 1, t, t².
        add = [[x ^ y for y in field] for x in field]
        mul = [[0 if x == 0 or y == 0 else 1 + (x + y - 2) % 3 for y in field] for x in field]
        return add, add, mul
    assert q in (2, 3, 5)
    return ([[(x + y) % q for y in field] for x in field],
            [[(x - y) % q for y in field] for x in field],
            [[(x * y) % q for y in field] for x in field])


def point_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def encode(points, q):
    mask = 0
    for x, y in points:
        mask |= 1 << (q * x + y)
    return mask


def sidon(mask, q, add):
    points = [divmod(i, q) for i in point_indices(mask)]
    pairs = list(combinations_with_replacement(points, 2))
    sums = {(add[x][u], add[y][v]) for (x, y), (u, v) in pairs}
    return len(sums) == len(pairs)


def mask_suite(q):
    if q <= 4:
        return range(1 << (q * q))
    # All masks of size at most two. Also cover complete rows, columns,
    # parabolas, the full plane and a three-point pattern.
    field = range(q)
    points = list(product(field, repeat=2))
    masks = {encode(subset, q) for k in (0, 1, 2) for subset in combinations(points, k)}
    for m, c in points:
        masks.add(encode(((x, (m * x + c) % q) for x in field), q))
        masks.add(encode(((x, (x * x + m * x + c) % q) for x in field), q))
    masks.update(encode(((x, y) for y in field), q) for x in field)
    masks.update([encode(points, q), encode([(0, 0), (1, 0), (0, 1)], q)])
    return sorted(masks)


def check_profile(q, f, tables, masks):
    add, sub, mul = tables
    field = range(q)
    points = list(product(field, repeat=2))
    graphs = [[encode(((x, add[add[f[x]][mul[m][x]]][c]) for x in field), q)
               for c in field] for m in field]
    quadratic = tuple(mul[x][x] for x in field)
    if f == quadratic:
        # Build translated templates by adding the shift to each point of T_d.
        shifted = [[encode(((add[a][u], add[h][add[quadratic[u]][d]]) for u in field), q)
                    for d in field] for a, h in points]
        for templates in shifted:
            for template in templates:
                assert template.bit_count() == q
                assert sidon(template, q, add) == (add[1][1] != 0)

    union_counts = Counter()
    for intercepts in product(field, repeat=q):
        union = 0
        for m, c in enumerate(intercepts):
            union |= graphs[m][c]
        union_counts[union] += 1
        for m in field:
            assert [c for c in field if graphs[m][c] & ~union == 0] == [intercepts[m]]
        if f == quadratic:
            full_offsets = []
            for (a, h), templates in zip(points, shifted):
                full = sum(1 << d for d, template in enumerate(templates) if template & ~union == 0)
                slope = sub[0][add[a][a]]
                offset = sub[sub[intercepts[slope]][mul[a][a]]][h]
                assert full == 1 << offset
                full_offsets.append(full)
            for offsets in range(1 << q):
                successful_shifts = sum(bool(offsets & full) for full in full_offsets)
                assert successful_shifts == q * offsets.bit_count()

    residual_bits = [[1 << sub[sub[y][f[x]]][mul[m][x]] for x, y in points] for m in field]
    for mask in masks:
        vacancies = sum(count for union, count in union_counts.items() if mask & union == 0)
        allowed_counts = []
        indices = list(point_indices(mask))
        for residuals in residual_bits:
            forbidden = 0
            for i in indices:
                forbidden |= residuals[i]
            allowed_counts.append(q - forbidden.bit_count())
        assert vacancies == prod(allowed_counts)
        if len(indices) == 2:
            # Equal abscissas give two forbidden intercepts at every slope.
            # At distinct abscissas there is exactly one coincidence.
            same_column = indices[0] // q == indices[1] // q
            expected = (q - 2) ** q if same_column else (q - 1) * (q - 2) ** (q - 1)
            assert vacancies == expected
    assert sum(union_counts.values()) == q ** q


def main():
    for q in (2, 3, 4, 5):
        tables = field_tables(q)
        quadratic = tuple(tables[2][x][x] for x in range(q))
        profiles = list(product(range(q), repeat=q)) if q <= 3 else [quadratic]
        masks = mask_suite(q)
        for f in profiles:
            check_profile(q, f, tables, masks)
        print(f"F_{q} checked {len(profiles)} profile(s), {q**q} intercept choices, "
              f"{len(masks)} masks per profile, all {2**q} offset lists and {q*q} shared shifts")


if __name__ == "__main__":
    main()
