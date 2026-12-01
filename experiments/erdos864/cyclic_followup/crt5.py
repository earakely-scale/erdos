"""Search the four multiplicative fibers of the witness modulo 305."""

import argparse
from math import isqrt

from subgroups import primes_up_to, subgroup_generator, sum_cosets


# The symmetric admissible subsets of Z/5Z using only the zero field coordinate.
VERTICAL = ((), (0,), (1, 4), (2, 3), (0, 1, 4), (0, 2, 3))


def base_tags(p, order, subgroup, second):
    """Used nonzero-field tags in each quotient class, or None on a collision."""
    fibers = [(1, 1), (2, second), (3, -second), (4, -1)]
    used = [set() for _ in range(5)]
    for i, (label, scale) in enumerate(fibers):
        for j in range(i, len(fibers)):
            other_label, other_scale = fibers[j]
            dest = (label + other_label) % 5
            # Inside a fiber, choose ratios up to inversion. Between fibers
            # both labels determine the order, so all ratios are needed.
            ratios = subgroup[:(order + 1) // 2] if i == j else subgroup
            for ratio in ratios:
                value = (scale + other_scale * ratio) % p
                if value == 0:
                    if dest == 0:
                        continue
                    return None
                tag = pow(value, order, p)
                if tag in used[dest]:
                    return None
                used[dest].add(tag)
    return used


def vertical_compatible(p, order, second, used, vertical):
    added = [set() for _ in range(5)]
    fibers = [0, 1, second, -second, -1]
    tags = [pow(scale, order, p) for scale in fibers]
    for t in vertical:
        for label in range(1, 5):
            dest = (t + label) % 5
            tag = tags[label]
            if tag in used[dest] or tag in added[dest]:
                return False
            added[dest].add(tag)
    return True


def above(p, size):
    return 3 * size**2 > 20 * p


def search(limit):
    prime = primes_up_to(limit)
    tested = 0
    hits = []
    for order in range(3, isqrt(10 * limit - 2) // 4 + 1, 2):
        size = 4 * order
        max_p = min(limit, (3 * (size + 3)**2 - 1) // 20)
        for index in range(8 * order // 5, (max_p - 1) // order + 1):
            p = 1 + order * index
            if p == 5 or not prime[p] or size**2 > 10 * p - 2:
                continue
            options = [t for t in VERTICAL if above(p, size + len(t))
                       and (size + len(t))**2 - (0 in t) <= 10 * p - 2]
            if not options:
                continue
            tested += 1
            generator = subgroup_generator(p, order, index)
            # A collision in the first fiber rules out every second fiber.
            if sum_cosets(p, order, generator) is None:
                continue
            subgroup = [1]
            for _ in range(1, order):
                subgroup.append(subgroup[-1] * generator % p)
            primitive = subgroup_generator(p, p - 1, 1)
            second = 1
            for _ in range(index):
                used = base_tags(p, order, subgroup, second)
                if used is not None:
                    for t in options:
                        if vertical_compatible(p, order, second, used, t):
                            mask = sum(1 << x for x in t)
                            hits.append((p, size + len(t), order, generator, second, mask))
                second = second * primitive % p
    return tested, sorted(hits)


def unroll(p, fibers):
    inverse = pow(p, -1, 5)
    return sorted(value + p * ((label - value) * inverse % 5) for label, value in fibers)


def witness(p, order, generator, second, mask):
    subgroup = {pow(generator, i, p) for i in range(order)}
    fibers = {(label, scale * x % p) for label, scale in enumerate([0, 1, second, -second, -1])
              if label for x in subgroup}
    fibers.update((label, 0) for label in range(5) if (mask >> label) & 1)
    return unroll(p, fibers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int)
    args = parser.parse_args()
    if args.limit < 7:
        parser.error("the prime limit must be at least 7")
    tested, hits = search(args.limit)
    print(f"Primes p <= {args.limit}, with modulus 5p")
    print(f"(p, subgroup_size) candidates tested: {tested}")
    print("p size subgroup_size generator second_coset vertical_mask")
    for row in hits:
        print(*row)


if __name__ == "__main__":
    main()
