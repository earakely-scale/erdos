#!/usr/bin/env python3
"""Exact checks of parameters, modular lifts, and the padded obstruction."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import floor
from pathlib import Path
from runpy import run_path


accepted = run_path(str(Path(__file__).resolve().parents[1] / "hypergraph-deletion" / "check.py"))
deletion_histogram = accepted["deletion_histogram"]
expansion = accepted["expansion"]
sidon_conflicts = accepted["sidon_conflicts"]


def check_parameters():
    deletion_exponent = 260720
    transcript_denominator = 130350
    size_constant = 65174
    deficit_ratio = Fraction(1, 2) + Fraction(1, 2**18)
    mean_gap = Fraction(1, 2**20)
    margin_ratio = Fraction(1, 2**19)

    assert Fraction(1050 * 3600, 29) * deficit_ratio < size_constant
    slack = 1 - deficit_ratio - Fraction(size_constant, transcript_denominator)
    assert slack > 2 * mean_gap
    assert 3 * transcript_denominator < 2**19
    assert deletion_exponent - (2 * transcript_denominator + 19) == 1

    assert Fraction(1, 2) < Fraction(8, 5) * deficit_ratio < 1
    assert 1 - 2 * (1 - deficit_ratio + margin_ratio) == Fraction(1, 2**18)
    assert mean_gap**2 / 16 == Fraction(1, 2**44)
    assert Fraction(2**11, 2**60) == Fraction(1, 2**49)
    assert Fraction(1, 2**44) - Fraction(1, 2**49) > Fraction(1, 2**45)
    assert deletion_exponent + 23 < 2**19
    assert deletion_exponent + 19 == 260739
    assert 720 + 28 * deletion_exponent == 7_300_880
    print(f"Mean gap slack {slack}, final margin 2^-260739, threshold 2^7300880")


def exact_expectation(n, tau, counts, delta):
    weights = [delta**k * (1 - delta)**(n - k) for k in range(n + 1)]
    return sum(
        count * weights[deleted] * (n - deleted - tau + drop)
        for (deleted, drop), count in counts.items()
    )


def check_modular_lifts():
    for modulus, values in (
        (7, (7, 8, 10, 14, 15, 24)),
        (7, (7, 8, 10, 14, 15, 17)),
        (7, (7, 8, 10, 14, 24)),
        (7, (7, 8, 10, 14, 15, 21, 24)),
        (1, (1, 2, 3, 4)),
    ):
        fibers = defaultdict(list)
        for value in sorted(values):
            fibers[value % modulus].append(value)
        pair_sums = [(a + b) % modulus for a, b in combinations_with_replacement(fibers, 2)]
        assert len(set(pair_sums)) == len(pair_sums)

        edges = sidon_conflicts(values)
        tau, counts = deletion_histogram(len(values), sorted(edges))
        duplicate_count = len(values) - len(fibers)
        alpha = len(values) - tau
        for delta in (Fraction(0), Fraction(1, 19), Fraction(1, 3), Fraction(1)):
            expectation = exact_expectation(len(values), tau, counts, delta)
            assert expectation <= (1 - delta) * alpha + 2 * delta * duplicate_count
            if max(map(len, fibers.values())) <= 2:
                gaps = Counter(points[1] - points[0] for points in fibers.values() if len(points) == 2)
                formula = (
                    (len(fibers) - duplicate_count) * (1 - delta)
                    + duplicate_count * (1 - delta**2)
                    + sum(1 - (1 - (1 - delta)**2)**count for count in gaps.values())
                )
                assert expectation == formula
        print(f"Modulus {modulus}, lifts {values}, alpha {alpha}")


def check_padded_obstruction():
    q, blocks = 4, 2
    delta = Fraction(1, 4 * q**2)
    m = 4 * q**3 * blocks
    isolate_count = m - blocks * (q**2 - q + 1)
    removed_isolates = 5 * q * blocks // 8 - blocks
    block_size, block_edges = expansion(q, private_per_pair=2)

    values = []
    expected_edges = set()
    core_mask = 0
    coordinate = 0
    for _ in range(blocks):
        start = len(values)
        core = [8**i for i in range(coordinate, coordinate + q)]
        values.extend(core)
        core_mask |= ((1 << q) - 1) << start
        coordinate += q
        for left, right in combinations(core, 2):
            anchor = 8**coordinate
            values.extend((anchor, anchor + left - right))
            coordinate += 1
        expected_edges.update(edge << start for edge in block_edges)
    values.extend(8**i for i in range(coordinate, coordinate + isolate_count))

    assert len(set(values)) == len(values)
    assert sidon_conflicts(values) == expected_edges
    assert all((edge & core_mask).bit_count() == 2 for edge in expected_edges)
    s_size = len(values) - q * blocks - removed_isolates
    assert s_size == m - floor(5 * delta * m / 8)
    assert len(values) - s_size <= 2 * delta * m

    tau, counts = deletion_histogram(block_size, block_edges)
    assert tau == q - 1
    assert counts[1, 1] == q**2
    assert len(values) - blocks * tau == m
    block_alpha = exact_expectation(block_size, tau, counts, delta)
    excess = blocks * (block_alpha - (1 - delta) * (block_size - tau))
    assert excess >= Fraction(blocks, 32)
    assert Fraction(blocks, 32) == Fraction(q, 8) * delta**2 * m
    print(f"Padded obstruction on {len(values)} integers, expected excess {float(excess):.6f}")


if __name__ == "__main__":
    check_parameters()
    check_modular_lifts()
    check_padded_obstruction()
