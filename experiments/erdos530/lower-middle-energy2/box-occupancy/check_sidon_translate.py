"""Exhaust the translation variance formula for small finite abelian groups."""

from fractions import Fraction
from itertools import combinations_with_replacement, product


def encode(indices):
    return sum(1 << index for index in indices)


def check_group(moduli):
    elements = list(product(*(range(m) for m in moduli)))
    index = {x: i for i, x in enumerate(elements)}
    v = len(elements)
    masks = range(1 << v)
    members = [[j for j in range(v) if mask & (1 << j)] for mask in masks]
    add = [[index[tuple((a + b) % m for a, b, m in zip(x, y, moduli))]
            for y in elements] for x in elements]
    sub = [[index[tuple((a - b) % m for a, b, m in zip(x, y, moduli))]
            for y in elements] for x in elements]
    translates = [[encode(add[z][a] for a in members[mask]) for z in range(v)]
                  for mask in masks]
    self_hits = [[(mask & shifted).bit_count() for shifted in translates[mask]]
                 for mask in masks]

    templates = 0
    for template in masks:
        points = members[template]
        pair_sums = [add[a][b] for a, b in combinations_with_replacement(points, 2)]
        if len(set(pair_sums)) != len(pair_sums):
            continue
        templates += 1
        t = len(points)
        represented = {sub[a][b] for a in points for b in points}
        missing = set(range(1, v)) - represented
        assert len(missing) == v - 1 - t * (t - 1)

        for image in masks:
            i = image.bit_count()
            hits = [(image & shifted).bit_count() for shifted in translates[template]]
            assert sum(hits) == i * t
            # All three expressions below use the common denominator v².
            variance = v * sum(h * h for h in hits) - (i * t) ** 2
            base = (t - 1) * i * (v - i)
            correction = len(missing) * i**2 - v * sum(self_hits[image][d] for d in missing)
            assert variance == base + correction
            assert variance <= base + len(missing) * min(i**2, (v - i)**2)
            if t * t == v:
                assert 2 * variance <= (t - 1) * v**2

    def fixture(image_points, template_points, expected_hits, expected_variance):
        image = encode(image_points)
        template = encode(template_points)
        hits = [(image & shifted).bit_count() for shifted in translates[template]]
        assert hits == expected_hits
        mean = Fraction(sum(hits), v)
        variance = sum((h - mean)**2 for h in hits) / v
        assert variance == expected_variance
        print(f"  I={image_points}, T={template_points}, H={hits}, variance={variance}")

    print(f"G={moduli}: {templates} strict Sidon templates, {templates * len(masks)} image/template pairs")
    if moduli == (7,):
        fixture([0, 1, 3], [0, 1, 3], [3, 1, 1, 1, 1, 1, 1], Fraction(24, 49))
    if moduli == (8,):
        fixture([0, 1, 3], [0, 1, 3], [3, 1, 1, 1, 0, 1, 1, 1], Fraction(39, 64))
        fixture([0, 4], [0, 1, 3], [1, 1, 0, 1, 1, 1, 0, 1], Fraction(3, 16))
    if moduli == (4,):
        fixture([0, 1], [0, 1], [2, 1, 0, 1], Fraction(1, 2))
    return templates * len(masks)


if __name__ == "__main__":
    groups = [(v,) for v in range(1, 11)] + [(2, 2), (2, 3), (2, 4), (3, 3)]
    total = sum(check_group(moduli) for moduli in groups)
    print(f"Verified {total} image/template pairs including every translate.")
