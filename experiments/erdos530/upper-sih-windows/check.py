"""Exact finite checks for the two families and the rank-two window proof."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path
import sys


EXPERIMENTS = Path(__file__).resolve().parents[2]
DICHOTOMY = EXPERIMENTS / "erdos530" / "upper-fibre-dichotomy"
sys.path[:0] = [str(DICHOTOMY), str(EXPERIMENTS / "erdos30" / "b3_slack")]
from constructions import erdos_turan

accepted = run_path(str(DICHOTOMY / "check.py"))
host = accepted["host"]
deletion, costs = accepted["DELETION"], accepted["COST"]
retention = tuple(1 - d for d in deletion)


def check_constants():
    accepted["check_costs"]()
    mean, energy = host.block_moments(deletion, F(1))
    assert mean == F(1, 2) and energy == F(10709, 40000)
    beta_sq = F(9, 32)
    assert max(F(1, 8), energy / 2) < F(183, 500)**2
    assert (F(183, 500) + F(4, 25) + F(1, 250))**2 < beta_sq
    a = F(1999, 2000)
    excess = a * (1 - a*a) / (2*a*a - 1)
    assert excess == F(7994001, 7984004000)
    upper = F(52578, 100000) + 2 * max(excess, F(97, 100000))
    assert (upper + F(1, 500) + F(1, 2000))**2 < beta_sq
    print("Squared cyclic and Erdős–Turán mean bounds:", F(1, 8), energy / 2)
    print("Container mean coefficient upper bound before the vanishing error:", upper)


def check_cyclic_windows():
    """Check the finite centered inequality underlying the equidistribution estimate."""
    cases = 0
    for construction, p in product((host.singer, host.bose, host.ruzsa), (5, 11, 17)):
        period, marks = construction(p)
        host.positive_differences(sorted(marks), period)
        weights = (*retention, F(0))
        width = isqrt(isqrt(period**3)) + 1
        sizes = {m for m in range(2, period, 2) if 2*m < period and 9*period <= 32*m}
        for size in sorted(sizes):
            lengths = Counter(8*x // size if x < size else 8 for x in range(period))
            padded = [lengths[i] + width for i in range(9)]
            total = sum(padded)
            average = sum(length*w for length, w in zip(padded, weights)) / total
            variance = sum(length*(w-average)**2 for length, w in zip(padded, weights))
            bound = 1 + F(len(marks)-1, width) - F(len(marks)**2, total)
            for unit in (1, 2, period - 1):
                if gcd(unit, period) != 1:
                    continue
                for shift in (0, size // 4, size - 1, period - 1):
                    residues = [(shift + unit*x) % period for x in marks]
                    counts = Counter(8*x // size if x < size else 8 for x in residues)
                    mu = sum(w * counts[i] for i, w in enumerate(weights))
                    moment = sum(F(counts[i]**2, length) for i, length in enumerate(padded))
                    assert moment <= 1 + F(len(marks)-1, width)
                    assert (mu - len(marks)*average)**2 <= bound * variance
                    cases += 1
    print("Cyclic template, window and affine-image checks:", cases)


def check_erdos_turan_windows():
    cases = 0
    for p in (2, 3, 5, 11, 29, 101):
        natural_size, marks = erdos_turan(p)
        assert len({x + y for x, y in combinations_with_replacement(marks, 2)}) == p*(p+1)//2
        for size, step, sign in product((18, natural_size-4, natural_size, 3*p*p+1), (1, 2, 5), (-1, 1)):
            width = 2*step*p
            for start in (-width*p//3, -1, 0, size//2, size-1, width*p):
                left, right = sorted((start, start + sign*width*p))
                points = [start + sign*step*x for x in marks]
                counts = Counter(8*x // size for x in points if 0 <= x < size)
                assert sum(counts.values()) <= min(p, F(size, width) + 2)
                average = F(0)
                for i, weight in enumerate(retention):
                    length = max(0, min(right, F(size*(i+1), 8)) - max(left, F(size*i, 8)))
                    fraction = F(length, width)
                    assert abs(counts[i] - fraction) <= 2
                    average += weight * fraction
                mu = sum(weight*counts[i] for i, weight in enumerate(retention))
                assert abs(mu - average) <= 2 * sum(retention)
                assert average**2 <= F(size*10709, 80000*step)
                cases += 1
    print("Erdős–Turán translations, reflections, dilations and clips:", cases)


def check_box(size, lengths, steps, radii, modulus, directions):
    """Check the shift cover, cost majorant and Sidon second moment on one box."""
    def group_sum(x, y):
        return ((x[0] + y[0]) % modulus, (x[1] + y[1]) % modulus)

    def shift(i, j):
        a, b = directions
        return ((i*a[0] + j*b[0]) % modulus, (i*a[1] + j*b[1]) % modulus)

    def site(i, j):
        return 1 + i*steps[0] + j*steps[1]

    box = list(product(*(range(length) for length in lengths)))
    shifts = list(product(*(range(r) for r in radii)))
    sites = {site(*u) for u in box}
    assert len(sites) == len(box) and max(sites) < size
    sums = {}
    for u, v in combinations_with_replacement(box, 2):
        label_sum = group_sum(shift(*u), shift(*v))
        if sums.setdefault(site(*u) + site(*v), label_sum) != label_sum:
            return Counter()

    labels = {shift(*u) for u in box}
    K = {shift(*r) for r in shifts}
    delta = {shift(i, j) for i in range(1-lengths[0], lengths[0])
             for j in range(1-lengths[1], lengths[1])}
    cover_count = ((2*lengths[0]-2)//radii[0]+1) * ((2*lengths[1]-2)//radii[1]+1)
    assert len(delta) <= cover_count * len(K)

    missed = defaultdict(lambda: F(1))
    enlarged = defaultdict(lambda: F(1))
    predecessors = defaultdict(set)
    original_cost = F(0)
    for i, j in box:
        block = 8*site(i, j) // size
        missed[shift(i, j)] *= deletion[block]
        original_cost += costs[block]
        for a, b in shifts:
            predecessors[i+a, j+b].add(block)
    different = 0
    expanded_cost = F(0)
    for u, blocks in predecessors.items():
        chosen = min(blocks, key=lambda b: (deletion[b], b))
        enlarged[shift(*u)] *= deletion[chosen]
        expanded_cost += costs[chosen]
        if u[0] < lengths[0] and u[1] < lengths[1]:
            different += int(8*site(*u) // size != chosen)
    distance = sum(d*(r-1) for d, r in zip(steps, radii))
    assert different <= 7*(distance+1)
    extra = len(predecessors) - len(box)
    assert expanded_cost <= original_cost + (different + extra)*max(costs)
    w = {t: 1 - miss for t, miss in missed.items()}
    majorant = {t: 1 - miss for t, miss in enlarged.items()}
    energy = sum(value**2 for value in majorant.values())
    assert energy <= expanded_cost
    assert all(w[t] <= majorant[group_sum(t, b)] for t, b in product(labels, K))

    report = Counter(boxes=1, repeated_labels=int(len(labels) < len(box)),
                     repeated_shifts=int(len(K) < len(shifts)),
                     folded_expansions=int(len({site(*u) for u in predecessors}) < len(predecessors)))
    if modulus == 4:
        base = {(0, 0), (0, 1), (1, 0)}
    else:
        base = {(j, j*j % modulus) for j in range(modulus)}
    pair_sums = {group_sum(x, y) for x, y in combinations_with_replacement(sorted(base), 2)}
    assert 2*len(pair_sums) == len(base)*(len(base)+1)
    for offset in product(range(modulus), repeat=2):
        template = {group_sum(mark, offset) for mark in base}
        active = labels & template
        n = len(active)
        assert n*(n-1) <= len(delta)-1
        counts = Counter(group_sum(t, b) for t, b in product(active, K))
        mu = sum(w[t] for t in active)
        assert sum(c*c for c in counts.values()) <= len(K)*(n + len(K)-1)
        assert mu*len(K) <= sum(c*majorant[t] for t, c in counts.items())
        assert mu**2*len(K) <= (n + len(K)-1)*energy
        report["templates"] += 1
    return report


def check_boxes():
    report = Counter()
    for lengths in ((1, 6), (2, 2), (3, 4), (4, 5)):
        height, width = lengths
        for steps in ((width, 1), (2*width-1, 1), (2*width+3, 1), (3, 5)):
            size = 7 + sum(step*(length-1) for step, length in zip(steps, lengths))
            radii = {(1, 1), (1, min(3, width)), (min(2, height), min(2, width))}
            directions = (((1, 0), (0, 1)), ((0, 0), (1, 0)), ((1, 0), (1, 0)),
                          ((2, 1), (1, 2)), ((steps[0], 0), (steps[1], 0)))
            for r, modulus, g in product(sorted(radii), (3, 4, 5), directions):
                report.update(check_box(size, lengths, steps, r, modulus, g))
    assert all(report[key] for key in ("repeated_labels", "repeated_shifts", "folded_expansions"))
    print("Finite rank-two checks:", dict(sorted(report.items())))


def check_integer_descriptions():
    """Each affine-basis record must specify one complete list of in-range fibres."""
    box = list(product(range(4), range(5)))
    slopes = (-10**6, -7, -2, -1, 0, 1, 3, 8, 10**6)
    basis_sizes = Counter()
    for interval in (1, 4, 11):
        descriptions = {}
        for a, b, origin in product(slopes, slopes, (-10**6, -2, 0, 4, 10**6)):
            fibres = tuple(((i, j), value) for i, j in box
                           if 0 <= (value := origin + a*i + b*j) < interval)
            basis = fibres[:2]
            if len(basis) == 2:
                ((i0, j0), _), ((i1, j1), _) = basis
                for (i, j), value in fibres[2:]:
                    if (i1-i0)*(j-j0) != (j1-j0)*(i-i0):
                        basis += (((i, j), value),)
                        break
            assert descriptions.setdefault(basis, fibres) == fibres
            basis_sizes[len(basis)] += 1
    assert set(basis_sizes) == {0, 1, 2, 3}
    print("Integer maps by number of recorded basis points:", dict(sorted(basis_sizes.items())))


if __name__ == "__main__":
    check_constants()
    check_cyclic_windows()
    check_erdos_turan_windows()
    check_boxes()
    check_integer_descriptions()
