"""Exact census over every completion of three small planted hosts."""

import argparse
from collections import Counter
from itertools import combinations
from math import comb

from hosts import MINIMIZERS, is_sidon, sample_space


def census(family, n, expected_mask, requested):
    plant, pool, parameters = sample_space(family, n)
    sites = sorted(plant | set(pool))
    if family == "resonant":
        stride, w = parameters["stride"], parameters["width"]
        sites_model = [a % stride + 2*w*(a//stride) for a in sites]
    else:
        sites_model = sites
    optional = {a: 1 << i for i, a in enumerate(pool)}
    flags = [optional.get(a, 0) for a in sites]
    budget = n - len(plant)
    by_mask = {}

    def visit(start, marks, sums, mask, left):
        size = marks.bit_count()
        if mask not in by_mask or size > by_mask[mask][0]:
            by_mask[mask] = (size, marks)
        for i in range(start, len(sites)):
            flag = flags[i]
            if flag and left == 0:
                continue
            a = sites_model[i]
            new_sums = (marks << a) | (1 << (2*a))
            if not sums & new_sums:
                visit(i+1, marks | (1 << a), sums | new_sums, mask | flag, left-bool(flag))

    visit(0, 0, 0, 0, budget)
    histogram = Counter()
    minimum = n+1
    selected = None
    for chosen in combinations(range(len(pool)), budget):
        mask = sum(1 << i for i in chosen)
        best = by_mask[0]
        sub = mask
        while sub:
            best = max(best, by_mask.get(sub, (0, 0)))
            sub = (sub-1) & mask
        size, marks = best
        witness = [a for a, model in zip(sites, sites_model) if marks & (1 << model)]
        assert len(witness) == size and is_sidon(witness)
        assert all(a in plant or optional[a] & mask for a in witness)
        histogram[size] += 1
        if size < minimum or (size == minimum and mask < first):
            minimum, first, worst_witness = size, mask, witness
        if mask == requested:
            selected = mask, witness
    assert sum(histogram.values()) == comb(len(pool), budget)
    assert first == expected_mask
    print(f"{family} N={n} plant={len(plant)} pool={len(pool)} choose={budget} "
          f"counts={dict(sorted(histogram.items()))} plant_s={by_mask[0][0]} "
          f"first_min_mask={first} witness={worst_witness}")
    if requested is not None:
        if selected is None:
            raise ValueError("mask is not a completion")
        print(f"mask={requested} optimal_sidon={selected[1]}")


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--family", choices=[f for f, _, _ in MINIMIZERS])
    parser.add_argument("--mask", type=int, help="print an optimal subset for this completion")
    args = parser.parse_args()
    if args.mask is not None and args.family is None:
        parser.error("--mask needs --family")
    for family, n, mask in MINIMIZERS:
        if args.family in (None, family):
            census(family, n, mask, args.mask)


if __name__ == "__main__":
    main()
