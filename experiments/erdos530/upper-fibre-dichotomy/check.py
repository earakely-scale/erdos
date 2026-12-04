"""Reproduce the constants, finite examples and block certificates in NOTES.md."""

from collections import Counter
from fractions import Fraction as Q
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt, prod
from pathlib import Path

import blocks


def load_host():
    path = Path(__file__).resolve().parents[1] / "upper-hosts" / "check.py"
    spec = spec_from_file_location("eight_block_host", path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


host = load_host()
DELETION = tuple(Q(d, 100) for d in host.EIGHT_BLOCKS)
COST = tuple(Q(c, 100) for c in (25, 20, 50, 26, 20, 19, 52, 32))


def check_costs():
    smallest = []
    cases = 0
    for size in range(1, 6):
        slacks = []
        for indices in combinations_with_replacement(range(8), size):
            hit = 1 - prod(DELETION[i] for i in indices)
            slacks.append(sum(COST[i] for i in indices) - hit**2)
        smallest.append(min(slacks))
        cases += len(slacks)
    assert cases == 1286 and min(smallest) == Q(1, 625) and 6 * min(COST) > 1
    sparse = sum(COST) / 8 - min(COST) / 5
    assert sparse == Q(267, 1000)
    _, (double_energy, period) = host.block_extrema(DELETION)
    ceiling = Q(52578, 100000)
    assert period == Q(3, 4) and double_energy / 2 == Q(13822219, 50000000)
    assert max(sparse, double_energy / 2, Q(1, 4)) < ceiling**2
    a = Q(1999, 2000)
    excess = a * (1 - a**2) / (2 * a**2 - 1)
    root_two_upper = Q(283, 200)
    assert root_two_upper**2 > 2
    extra = root_two_upper * max(excess, Q(97, 100000))
    # One thousandth of m remains even after the stated edits and container excess.
    assert (ceiling + extra + Q(1, 500) + Q(1, 1000))**2 < Q(9, 32)
    print("Fibre costs:", cases, "multisets, least slack", min(smallest))
    print("Sparse-domain and full-period squared bounds:", sparse, double_energy / 2)
    print("Container excess per sqrt(v):", excess, "(finite group),",
          Q(97, 100000), "(integer interval)")


def check_four_class_rates():
    # k/d tends to sqrt(27/64) on the split ruler. Each of the two projected
    # container families controls fewer than 7d/10 of its sites.
    ratio_squared = Q(27, 64)
    factors = ((1 + Q(96, 2000)) * Q(101, 100), Q(115, 108) * Q(201, 200))
    assert all(f**2 * ratio_squared < Q(7, 10)**2 for f in factors)
    beta_squared = Q(9, 32)
    assert Q(1, 20)**2 < beta_squared / 100
    assert Q(81, 100)**2 < Q(2, 3) and beta_squared < Q(54, 100)**2
    assert Q(81, 100) - Q(54, 100) > Q(13, 50)
    assert Q(13, 50) * Q(2, 3) > Q(1, 6)
    assert beta_squared * Q(14, 43)**2 > Q(1, 6)**2
    print("Split ruler: both projected caps below 7d/10, exception rate above 1/6")


def check_rigidity():
    cases = 0
    for m in range(6, 24):
        for holes in range(m // 5 + 1):
            for omitted in combinations(range(m), holes):
                domain = set(range(m)).difference(omitted)
                for d in range(1, holes + 1):
                    assert any(x + d in domain and x + d + 1 in domain for x in domain)
                sites = sorted(domain)
                assert max(b - a for a, b in zip(sites, sites[1:])) <= holes + 1
                cases += 1
    print("Dense domains checked for the increment induction:", cases)


def check_orbit_windows():
    """Small product groups, including repeated visits and more than one coset."""
    cases = 0
    for v in range(2, 9):
        m = 41
        # The digit coordinates are Freiman on this domain, since 0+1 and 1+1 cause no carry.
        domain = [x for x in range(m) if x % 4 in (0, 1)]
        for keep_digit in (False, True):
            def label(x):
                return (x // 4 % v, (x % 4) * keep_digit)

            sums = {}
            for x, y in combinations_with_replacement(domain, 2):
                z, a = label(x)
                t, b = label(y)
                val = ((z + t) % v, (a + b) % 3)
                assert sums.setdefault(x + y, val) == val
            missed = {}
            for x in domain:
                t = label(x)
                missed[t] = missed.get(t, 1) * DELETION[8 * x // m]
            group = [(j, c) for j in range(v) for c in range(3)]
            weight = {t: 1 - missed.get(t, 1) for t in group}
            energy = sum(h*h for h in weight.values())
            cost = sum(COST[8 * x // m] for x in domain)
            assert energy <= cost
            jumps = sum(weight[j, c] != weight[(j - 1) % v, c] for j, c in group)
            assert jumps <= 16 * 2
            for T in combinations(missed, 3):
                pair_sums = {((a+b) % v, (c+d) % 3)
                             for (a, c), (b, d) in combinations_with_replacement(T, 2)}
                if len(pair_sums) != 6:
                    continue
                mu = sum(weight[t] for t in T)
                for u in range(1, v + 1):
                    n = Counter(((j+i) % v, c) for j, c in T for i in range(u))
                    enlarged = {t: max(weight[(t[0]-i) % v, t[1]] for i in range(u))
                                for t in group}
                    assert sum(a*a for a in n.values()) <= u * (len(T) + u - 1)
                    assert sum(y*y for y in enlarged.values()) <= energy + jumps*u
                    assert u * mu <= sum(n[t] * y for t, y in enlarged.items())
                    cases += 1
    assert cases
    print("Finite group window checks:", cases)


def check_count_example():
    p = 4001
    assert all(p % j for j in range(2, isqrt(p) + 1))
    v, marks = host.ruzsa(p)
    a = Q(1999, 2000)
    k = 3999
    assert (k-1)**2 < a**2 * v <= k**2
    assert v == 16004000 and len(set(marks)) == 4000
    assert comb(len(marks), k) == 4000
    print("Ruzsa example at p = 4001:", k, "labels per subsystem,",
          comb(len(marks), k), "different subsystems")


if __name__ == "__main__":
    check_costs()
    check_four_class_rates()
    check_rigidity()
    check_orbit_windows()
    check_count_example()
    blocks.check_small_systems()
    blocks.classify(DELETION)
