"""Verify the order-two lifting criterion and short-box map on small groups."""

from collections import defaultdict
from itertools import combinations, permutations, product


def is_sidon(points, modulus):
    differences = {(a - b) % modulus for a, b in permutations(points, 2)}
    return len(differences) == len(points) * (len(points) - 1)


def can_lift(support, quotient):
    pairs = defaultdict(list)
    for a, b in permutations(support, 2):
        pairs[(a - b) % quotient].append((a, b))

    pivots = {}
    for representations in pairs.values():
        if len(representations) > 2:
            return False
        if len(representations) < 2:
            continue
        (a, b), (c, d) = representations
        coefficients = (1 << a) ^ (1 << b) ^ (1 << c) ^ (1 << d)
        value = 1 ^ (a < b) ^ (c < d)
        while coefficients:
            pivot = coefficients.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = coefficients, value
                break
            previous_coefficients, previous_value = pivots[pivot]
            coefficients ^= previous_coefficients
            value ^= previous_value
        if not coefficients and value:
            return False
    return True


def check_order_two():
    count = 0
    for quotient in range(1, 11):
        for size in range(quotient + 1):
            for support in combinations(range(quotient), size):
                brute = any(
                    is_sidon([a + quotient * e for a, e in zip(support, sheets)],
                             2 * quotient)
                    for sheets in product((0, 1), repeat=size)
                )
                assert can_lift(support, quotient) == brute, (support, quotient)
                count += 1
    print(f"{count} supports checked against explicit order-two lifts")


def check_short_boxes():
    count = 0
    for sheets in range(1, 6):
        for quotient in range(1, 16):
            for width in range(1, (quotient + 1) // 2 + 1):
                box = [(x + e * quotient, x + e * width)
                       for x in range(width) for e in range(sheets)]
                residues = defaultdict(set)
                for (a, image_a), (b, image_b) in product(box, repeat=2):
                    residues[(a + b) % (sheets * quotient)].add(
                        (image_a + image_b) % (sheets * width)
                    )
                assert all(len(images) == 1 for images in residues.values())
                count += 1
    print(f"{count} short boxes checked for sum preservation")


if __name__ == "__main__":
    check_order_two()
    check_short_boxes()
