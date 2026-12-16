#!/usr/bin/env python3
"""Check the split proof and all Bernstein coefficients for sampled odd antihole cones.

The rim is the complement of a cycle on vertices 0,...,n-1, with hub n.
Arithmetic uses integers and Fractions. Run with n=5 for the W5 negative control.
"""
import argparse
from fractions import Fraction
from functools import cache
from hashlib import sha256
from pathlib import Path
from random import Random
from struct import iter_unpack
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "alpha2"), str(HERE.parent)]
import alpha2_check as alpha
from linegraph.lg_check import bern_coeffs, bern_eval
from s7_check import cycle_adj
from wheel_check import gammas

if not __debug__:
    raise SystemExit("run without -O so the checks execute")


def stack(low, middle, high, shift):
    """Concatenate three equal-length blocks, with the low block first."""
    return low | (middle << shift) | (high << (2 * shift))


class Patterns:
    """One unsigned 16-bit integer per ternary pattern, in little-endian order."""

    def __init__(self, m):
        # At most 2^m splits, each of weight at most 4 (two winners of weight
        # at most 2 in the facet). Bit 15 stays available for comparisons.
        assert 4 * 2**m < 2**15
        self.m = m
        self.size = 3**m
        self.shifts = [16 * 3**v for v in range(m)]
        ones = 1
        splits = 1
        present = []
        for shift in self.shifts:
            present = [stack(p, p, p, shift) for p in present]
            present.append(stack(0, ones, ones, shift))
            ones = stack(ones, ones, ones, shift)
            splits = stack(splits, 2 * splits, splits, shift)
        self.den = splits
        self.guards = ones << 15
        self.present = [p * 0xffff for p in present]
        self.full_rim = self.guards
        for p in self.present[:-1]:
            self.full_rim &= p

    def over(self, values, bound):
        """Flag exactly the patterns with values > bound. No borrow between fields."""
        return self.guards ^ ((self.guards + bound - values) & self.guards)

    def integers(self, values):
        data = values.to_bytes(2 * self.size, "little")
        return (k for (k,) in iter_unpack("<H", data))

    def pivot_counts(self, pivots):
        """For each v, count all ordered splits with v in the union and both pivot sets."""
        @cache
        def pairs(d, left, right):
            # Each bit in a truth table indexes a subset of the first d vertices.
            if not left or not right:
                return 0
            if d == 0:
                return 1
            half = 1 << (d - 1)
            mask = (1 << half) - 1
            a0, a1 = left & mask, left >> half
            b0, b1 = right & mask, right >> half
            low = pairs(d - 1, a0, b0)
            high = pairs(d - 1, a1, b1)
            mixed = pairs(d - 1, a0, b1)
            if left == right:
                mixed *= 2
            else:
                mixed += pairs(d - 1, a1, b0)
            return stack(low, mixed, high, self.shifts[d - 1])

        counts = []
        for v, active in enumerate(self.present):
            truth = sum(1 << z for z, p in enumerate(pivots) if p & (1 << v))
            counts.append(pairs(self.m, truth, truth) & active)
        pairs.cache_clear()
        return counts


def weights(rim, samples, rng):
    if len(rim) == 5:
        # The S7 C5 control from s7_check.py, with a hub lighter than the rim.
        yield [486850, 341915, 87249, 239551, 586191, 1]
        return
    for i in range(samples):
        a = [2 * x for x in alpha.generic_a(rim, rng)]
        if i % 3 == 0:
            t = max(a) + 1
        elif i % 3 == 1:
            t = 1
        else:
            t = rng.choice(sorted(a)[:-1]) + 1
        yield a + [t]


def check_splits(rim, a, winners, cliques, cube):
    n = len(rim)
    hub = 1 << n
    rim_mask = hub - 1
    piv = alpha.pivots(n + 1, winners)
    rim_piv = alpha.pivots(n, alpha.rule(rim, a[:-1]))
    heavy = sum(1 << i for i in range(n) if a[i] > a[n])
    edges = [(1 << i) | (1 << ((i + 1) % n)) for i in range(n)]
    assert len(set(a)) == n + 1
    assert len({a[i] + a[(i + 1) % n] for i in range(n)}) == n

    # These one-copy tests imply Dom and the hub-split characterization for
    # every ordered pair A,B, including when only one copy contains the hub.
    for z, p in enumerate(piv):
        y = z & rim_mask
        assert p & rim_mask & ~rim_piv[y] == 0, ("Dom", a, z)
        light_clique = not (y & heavy) and all(y & e != e for e in edges)
        assert bool(p & hub) == light_clique, ("hub pivot", a, z)
        winner = winners[z]
        assert (winner & rim_mask).bit_count() + 2 * bool(winner & hub) <= 2

    counts = cube.pivot_counts(piv)
    for c in cliques:
        clique_sum = sum(x for v, x in enumerate(counts) if c & (1 << v))
        assert not cube.over(clique_sum, cube.den), ("Lemma C", a, c)

    rim_sum = sum(counts[:-1])
    # e_h = 0 gives the standalone rim. Lift its counts to e_h = 0, 1, 2.
    shift = cube.shifts[-1]
    rim_only = rim_sum & ((1 << shift) - 1)
    rim_bound = stack(rim_only, 2 * rim_only, rim_only, shift)
    assert not cube.over(rim_sum, rim_bound), ("rim domination", a)
    rim_excess = cube.over(rim_bound, 2 * cube.den)
    assert not (rim_excess & ~cube.full_rim), ("proper rim support", a)
    if n >= 7:
        assert not rim_excess, ("S7", a)

    hub_patterns = cube.over(counts[-1], 0)
    assert not (hub_patterns & cube.full_rim), ("two cliques cover the odd cycle", a)
    total = rim_sum + 2 * counts[-1]
    bad = cube.over(total, 2 * cube.den)
    assert not (bad & hub_patterns), ("two-clique bound", a)
    assert not (cube.over(total, rim_bound) & ~hub_patterns), ("no hub split", a)
    # The corner with only the hub retained has zero slack.
    assert (total >> (2 * shift)) & 0xffff == 2
    return total, bad.bit_count(), hub_patterns.bit_count()


def direct_check(n, winners, cube, total):
    """Independently enumerate all oriented splits and evaluate at a rational point."""
    m = n + 1
    hub = 1 << n
    rim_slack = bern_coeffs(winners, m, hub - 1, 2)
    hub_term = bern_coeffs(winners, m, hub, 0)
    slack = [r + 2 * h for r, h in zip(rim_slack, hub_term)]
    for s, d, t in zip(slack, cube.integers(cube.den), cube.integers(total)):
        assert s * d == (2 * d - t) * 2**m, "split enumeration disagrees"

    nums = list(range(1, m + 1))
    pi = [Fraction(j, m + 1) for j in nums]
    gamma = gammas({"n": n, "F": winners}, nums, m + 1)
    x = [p * (2 - p) * g**2 for p, g in zip(pi, gamma)]
    assert bern_eval(slack, m, pi) / 2**m == 2 - sum(x[:-1]) - 2 * x[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, choices=(5, 7, 9, 11), help="odd rim length")
    parser.add_argument("--samples", type=int, help="number of draws (512 by default, 1 fixed at n=5)")
    parser.add_argument("--seed", type=int, default=530)
    args = parser.parse_args()
    n = args.n
    samples = args.samples if args.samples is not None else (1 if n == 5 else 512)
    if samples < 1 or (n == 5 and samples != 1):
        parser.error("use a positive sample count and exactly one rule for the fixed W5 control")

    rim = cycle_adj(n)
    graph = rim + (0,)  # The complement of the cone has an isolated hub.
    cliques = alpha.maximal_independent(graph)
    cube = Patterns(n + 1)
    digest = sha256()
    seen = set()
    hub_patterns = 0
    failures = 0
    for a in weights(rim, samples, Random(args.seed)):
        winners = tuple(alpha.rule(graph, a))
        if winners in seen:
            continue
        if not seen:
            assert all(alpha.rule_direct(graph, a, z) == s for z, s in enumerate(winners))
        total, bad, hub_count = check_splits(rim, a, winners, cliques, cube)
        if not seen:
            direct_check(n, winners, cube, total)
        seen.add(winners)
        hub_patterns += hub_count
        failures += bad
        digest.update(total.to_bytes(2 * cube.size, "little"))
        if bad:
            least, index = min((Fraction(2 * d - t, d), i)
                               for i, (d, t) in enumerate(zip(cube.integers(cube.den), cube.integers(total))))
            pattern = [(index // 3**v) % 3 for v in range(n + 1)]
            print(f"weights={a} pattern={pattern} mean={2 - least} slack={least}")
            if n == 5:
                assert least == Fraction(-1, 8)
            else:
                return 1

    rules = len(seen)
    print(f"rim={n} draws={samples} distinct generic maximum rules={rules} seed={args.seed}")
    print(f"patterns={rules * cube.size} ordered splits={rules * 4**(n + 1)}")
    print(f"patterns with a hub split={hub_patterns} maximal cone cliques per rule={len(cliques)}")
    print("First rule matches direct winners, all independently enumerated coefficients, and rational point evaluation.")
    print(f"split counts sha256={digest.hexdigest()}")
    if n == 5:
        assert failures > 0
        print(f"negative coefficients={failures} minimum=-1/8 rc=1")
        return 1
    print("negative coefficients=0 minimum=0 rc=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
