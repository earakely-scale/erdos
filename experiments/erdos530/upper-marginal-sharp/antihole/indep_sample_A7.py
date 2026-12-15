#!/usr/bin/env python3
"""Independently sample maximum-weight rules on the complement of the 7-cycle."""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random


VERTICES = range(7)
MASKS = range(1 << 7)
MEMBERS = [tuple(v for v in VERTICES if mask & (1 << v)) for mask in MASKS]
SEED = 530
SAMPLES = 5000


def independent_sets():
    # Two distinct vertices are nonadjacent exactly at cyclic distance one.
    return [
        s for s in MASKS
        if all((v - u) % 7 in (1, 6) for u, v in combinations(MEMBERS[s], 2))
    ]


def sample_rule(rng, product_weights, independent, choices):
    while True:
        if product_weights:
            weights = [rng.randint(1, 4096) * rng.randint(1, 4096) for _ in VERTICES]
        else:
            weights = [rng.randint(1, 4096**2) for _ in VERTICES]
        score = {s: sum(weights[v] for v in MEMBERS[s]) for s in independent}
        if len(set(score.values())) == len(independent):
            break  # Distinct independent sets have distinct weights.
    return bytes(max(options, key=score.__getitem__) for options in choices)


def mask_permutations():
    return [
        [sum(1 << ((r + sign * v) % 7) for v in MEMBERS[x]) for x in MASKS]
        for sign in (1, -1) for r in VERTICES
    ]


def canonical_rule(rule, permutations):
    images = []
    for perm in permutations:
        image = bytearray(len(rule))
        for x, selected in enumerate(rule):
            image[perm[x]] = perm[selected]
        images.append(bytes(image))
    return min(images)


def rank_slack(rule, pi):
    """Compute the conditional inclusion probabilities by summing over subsets."""
    slack = Fraction(2)
    for v in VERTICES:
        bit = 1 << v
        others = [u for u in VERTICES if u != v]
        gamma = sum(
            prod(pi[u] if y & (1 << u) else 1 - pi[u] for u in others)
            for y in MASKS if not (y & bit) and rule[y | bit] & bit
        )
        slack -= pi[v] * (2 - pi[v]) * gamma**2
    return slack


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rules", type=Path, help="JSON table of canonical rules",
        default=Path(__file__).with_name("logs") / "rules_A7.json",
    )
    args = parser.parse_args()
    with args.rules.open() as stream:
        row_index = {bytes(rule): i for i, rule in enumerate(json.load(stream))}

    rng = Random(SEED)
    independent = independent_sets()
    choices = [[s for s in independent if (s & x) == s] for x in MASKS]
    permutations = mask_permutations()
    sampled = set()
    slacks = []
    print(f"seed = {SEED}")
    print(f"weight samples = {SAMPLES} ({SAMPLES // 2} uniform, "
          f"{SAMPLES // 2} products of two uniforms)")
    for i in range(SAMPLES):
        rule = sample_rule(rng, i >= SAMPLES // 2, independent, choices)
        representative = canonical_rule(rule, permutations)
        sampled.add(representative)
        if i == 0:
            print(f"sample 0 table row (zero-based) = {row_index.get(representative, 'missing')}")
        if (i + 1) % 20 == 0:
            pi = [Fraction(rng.randrange(33), 32) for _ in VERTICES]
            slack = rank_slack(rule, pi)
            if slack < 0:
                raise AssertionError(f"sample {i} has D = {slack} at pi = {pi}")
            slacks.append(slack)

    missing = sampled.difference(row_index)
    print(f"distinct table classes hit = {len(sampled) - len(missing)} of {len(row_index)}")
    print(f"distinct sampled classes missing = {len(missing)}")
    print(f"rational retention vectors checked = {len(slacks)}")
    print(f"minimum D = {min(slacks)}")
    return 1 if missing else 0


if __name__ == "__main__":
    raise SystemExit(main())
