"""Count translated parabola intersections and shared-shift events in prime planes."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def check_prime(p):
    plane = list(product(range(p), repeat=2))
    squares = {u * u % p for u in range(p)}
    strip = {(x, y) for x, y in plane if y in squares}
    assert len(strip) == p * (p + 1) // 2
    offset_events = []
    histograms = []
    vertical_hits = []

    for d in range(p):
        template = [(u, (u * u + d) % p) for u in range(p)]
        pair_sums = {((x + v) % p, (y + w) % p)
                     for (x, y), (v, w) in combinations_with_replacement(template, 2)}
        assert len(pair_sums) == p * (p + 1) // 2
        bad_shifts = 0
        counts = Counter()
        for index, (a, c) in enumerate(plane):
            translated = {((x + a) % p, (y + c) % p) for x, y in template}
            hits = len(strip & translated)
            counts[hits] += 1
            if d == 0 and a == 3:
                vertical_hits.append(hits)
            b = (c + d) % p
            if b == 0:
                assert hits == p
            else:
                roots = sum((u * u + b) % p == 0 for u in range(p))
                assert 2 * hits == p - 1 + roots
            # Clear the denominators in |hits/p - |strip|/p²| ≥ 1/4.
            if 4 * abs(p * hits - len(strip)) >= p * p:
                bad_shifts |= 1 << index
        histograms.append(counts)
        offset_events.append(bad_shifts)

    if p == 7:
        assert vertical_hits == [7, 3, 3, 4, 3, 4, 4]
        joint = offset_events[0] | offset_events[2] | offset_events[5]
        assert joint.bit_count() == 21
        print(f"F_7 vertical sweep {vertical_hits}; offsets 0, 2, 5 hit 21 of 49 shifts")

    expected = {(p - 1) // 2: p * (p - 1) // 2,
                (p + 1) // 2: p * (p - 1) // 2, p: p}
    assert all(counts == expected for counts in histograms)

    # A bit denotes one common shift of every listed template.
    # Union the measured events before counting, for every offset subset.
    tested = 0
    for size in range(p + 1):
        for offsets in combinations(range(p), size):
            joint = 0
            for d in offsets:
                joint |= offset_events[d]
            assert joint.bit_count() == p * size
            tested += 1
    assert tested == 2 ** p
    print(f"F_{p}: {p ** 3:,} intersections, {tested:,} offset subsets, "
          f"hit histogram for one offset {dict(sorted(histograms[0].items()))}")
    return tested


if __name__ == "__main__":
    total = sum(check_prime(p) for p in (5, 7, 11, 13, 17))
    print(f"Verified the exact shared-shift event count on {total:,} offset subsets.")
