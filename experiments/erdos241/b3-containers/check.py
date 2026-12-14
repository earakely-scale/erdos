"""Exact finite checks for the B3 graph reduction, fibres and constants."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path


def subsets(values):
    for size in range(len(values) + 1):
        yield from combinations(values, size)


def is_b3(points, modulus=None):
    seen = set()
    for triple in combinations_with_replacement(points, 3):
        total = sum(triple)
        if modulus is not None:
            total %= modulus
        if total in seen:
            return False
        seen.add(total)
    return True


def signed_values(seed):
    return [a + b - c for c in seed
            for a, b in combinations_with_replacement(seed, 2)
            if c != a and c != b]


def difference_counts(points):
    return Counter(a - b for a in points for b in points if a != b)


def check_seed_graphs():
    seed_cases = 0
    host_cases = 0
    for seed in subsets(range(13)):
        if len(seed) < 2 or not is_b3(seed):
            continue
        size = len(seed)
        pairs = [a + b for a, b in combinations_with_replacement(seed, 2)]
        shifts = difference_counts(seed)
        pair_counts = difference_counts(pairs)
        shift_counts = difference_counts(shifts)
        signed = signed_values(seed)
        assert len(pairs) == len(set(pairs))
        assert len(shifts) == size * (size - 1)
        assert len(set(signed)) == size**2 * (size - 1) // 2
        assert set(signed).isdisjoint(seed)
        assert max(pair_counts.values()) <= size
        assert all(pair_counts[d] == size for d in shifts)
        assert all(count <= 4 * pair_counts[d] for d, count in shift_counts.items())
        seed_cases += 1

        # Compute the same collision count by its sum values and by graph edges.
        if max(seed) >= 9:
            continue
        rest = sorted(set(range(9)).difference(seed))
        for sites in subsets(rest):
            loads = Counter(x + p for x in sites for p in shifts)
            energy = sum(load**2 for load in loads.values())
            weights = [shift_counts[y - x] for x, y in combinations(sites, 2)]
            diagonal = len(sites) * len(shifts)
            edges = sum(w > 0 for w in weights)
            assert energy == diagonal + 2 * sum(weights)
            assert diagonal**2 <= 27 * energy
            assert energy <= diagonal + 8 * size * edges
            if is_b3(seed + sites):
                assert edges == 0
            host_cases += 1
    print(f"Checked signed multiplicities on {seed_cases} B3 seeds and both graph counts on {host_cases} induced hosts.")


def peel(interval_size, seed, yes_points):
    shifts = set(difference_counts(seed))
    forbidden = set(difference_counts(shifts))
    active = set(range(interval_size)).difference(seed)
    neighbors = {x: {y for y in active if y - x in forbidden} for x in active}
    recorded = []
    while len(active) * len(shifts) >= 6 * interval_size:
        before = len(active)
        vertex = min(active, key=lambda x: (-len(neighbors[x] & active), x))
        active.remove(vertex)
        if vertex in yes_points:
            recorded.append(vertex)
            active.difference_update(neighbors[vertex])
            assert 24 * len(seed) * interval_size * (before - len(active)) >= len(shifts)**2 * before
    return tuple(recorded), active


def check_peeling():
    size = 80
    seed = (0, 1, 4, 16)
    extras = [x for x in range(size) if x not in seed and is_b3(seed + (x,))]
    yes_cases = 0
    for extra in extras:
        record, terminal = peel(size, seed, {extra})
        assert extra in terminal or extra in record
        assert len(terminal) * len(seed) * (len(seed) - 1) < 6 * size
        assert peel(size, seed, set(record)) == (record, terminal)
        yes_cases += bool(record)
    assert 0 < yes_cases < len(extras)
    print(f"Replayed all {len(extras)} one-point extensions, including {yes_cases} positive records.")


def subset_maxima(points):
    """All actual B3 maxima, by testing integer triples and taking subset maxima."""
    valid = []
    for mask in range(1 << len(points)):
        chosen = [x for i, x in enumerate(points) if mask & (1 << i)]
        valid.append(is_b3(chosen))
    best = [mask.bit_count() if ok else 0 for mask, ok in enumerate(valid)]
    for i in range(len(points)):
        bit = 1 << i
        for mask in range(len(best)):
            if mask & bit:
                best[mask] = max(best[mask], best[mask ^ bit])
    return valid, best


def check_fibres(bose_chowla):
    template_cases = 0
    for modulus in range(1, 13):
        for labels in subsets(range(modulus)):
            if not is_b3(labels, modulus):
                continue
            size = len(labels)
            signed = {value % modulus for value in signed_values(labels)}
            assert len(signed) == size**2 * (size - 1) // 2
            assert signed.isdisjoint(labels)
            assert size**3 - size**2 + 2 * size <= 2 * modulus
            template_cases += 1
    cases = 0
    for order, width, omitted in ((2, 3, 0), (3, 4, 0), (3, 3, 14), (3, 1, 20)):
        modulus, labels = bose_chowla(order, 3)
        assert is_b3(labels, modulus)
        interval_size = width * modulus - omitted
        points = [x for x in range(interval_size) if x % modulus in labels]
        fibres = [sum(1 << i for i, x in enumerate(points) if x % modulus == b)
                  for b in labels]
        valid, best = subset_maxima(points)
        occupied_by_size = Counter()
        for mask, actual in enumerate(best):
            hits = sum(bool(mask & fibre) for fibre in fibres)
            assert hits <= actual <= hits + width - 1
            if hits == mask.bit_count():
                assert valid[mask]
            occupied_by_size[mask.bit_count()] += hits
            cases += 1
        for q in (Fraction(1, 2), Fraction(1, 3)):
            mean = sum(hits * q**size * (1 - q)**(len(points) - size)
                       for size, hits in occupied_by_size.items())
            assert mean == sum(1 - (1 - q)**fibre.bit_count() for fibre in fibres)
    print(f"Checked {template_cases} cyclic templates and exact maxima for {cases} hosts, including partial periods.")


def check_six_site_obstruction(bose_chowla):
    example = (1, 53, 11, 89, 18, 148)
    assert is_b3((1, 11, 18), 26)
    assert 53 + 89 + 18 == 1 + 11 + 148 == 160
    assert not is_b3(example) and all(is_b3(five) for five in combinations(example, 5))

    modulus, labels = bose_chowla(7, 3)
    assert is_b3(labels, modulus)
    gaps = (2, 3, 5)
    groups = [[i for i in range(len(labels)) if i % 3 == j] for j in range(3)]
    points = [labels[i] + d * modulus for i in range(len(labels))
              for d in (0, gaps[i % 3])]
    valid, best = subset_maxima(points)
    fibres = [3 << (2 * i) for i in range(len(labels))]
    for mask, actual in enumerate(best):
        hits = sum(bool(mask & pair) for pair in fibres)
        full_types = sum(any(mask & fibres[i] == fibres[i] for i in group) for group in groups)
        assert actual == hits + min(2, full_types)

    gadgets = 0
    for seed in subsets(range(len(labels))):
        fixed = sum(1 << (2 * i) for i in seed)
        free_groups = [[i for i in group if i not in seed] for group in groups]
        free_sites = [2 * i + j for group in free_groups for i in group for j in (0, 1)]
        for x, y in combinations(free_sites, 2):
            assert valid[fixed | (1 << x) | (1 << y)]
        unsigned_residues = set()
        signed_residues = set()
        for i, j, k in product(*free_groups):
            six = fibres[i] | fibres[j] | fibres[k]
            assert not valid[fixed | six]
            for fibre_index in (i, j, k):
                for bit in (2 * fibre_index, 2 * fibre_index + 1):
                    assert valid[fixed | (six ^ (1 << bit))]
            a, a2 = points[2 * i:2 * i + 2]
            b, b3 = points[2 * j:2 * j + 2]
            c, c5 = points[2 * k:2 * k + 2]
            assert a2 + b3 + c == a + b + c5
            assert a2 + b3 - c5 == a + b - c
            unsigned_residues.add((a + b + c5) % modulus)
            signed_residues.add((a + b - c) % modulus)
        count = len(free_groups[0]) * len(free_groups[1]) * len(free_groups[2])
        assert len(unsigned_residues) == len(signed_residues) == count
        gadgets += count
    print(f"Checked gaps 2, 3 and 5 on {len(best)} exact maxima, all {1 << len(labels)} seeds and {gadgets} six-site obstructions.")


def exp_bounds(x):
    """Degree-24 Taylor sum and a geometric upper bound on its positive tail."""
    term = Fraction(1)
    total = term
    for i in range(1, 25):
        term *= x / i
        total += term
    return total, total + term * x / 25 / (1 - x / 26)


def check_constants():
    q = Fraction(1, 2)
    scores = [(1 - (1 - q)**length)**3 / (q * length) for length in range(1, 5)]
    peak = Fraction(343, 768)
    assert scores[2] == peak and max(scores[:2] + scores[3:]) < peak
    assert 1 / (5 * q) < peak  # All lengths at least five.
    white_cube = 2 / Fraction("0.574636066")
    threshold = white_cube / peak
    assert Fraction("7.79299173") < threshold < Fraction("7.79299174")
    assert 6 * peak == Fraction(343, 128) < white_cube
    rows = ((peak, "0.76438290", "0.76438291"),
            (2 * peak, "0.96306211", "0.96306212"),
            (6 * peak, "1.38897592", "1.38897593"),
            (white_cube * peak, "1.15839499", "1.15839500"),
            (white_cube, "1.51546428", "1.51546429"))
    for cube, low, high in rows:
        assert Fraction(low)**3 < cube < Fraction(high)**3

    left = Fraction("1.903813694")
    right = Fraction("1.903813695")
    assert exp_bounds(left)[1] < 1 + 3 * left
    assert exp_bounds(right)[0] > 1 + 3 * right

    def critical_cube(x):
        return 27 * x**2 / (1 + 3 * x)**3

    for factor, low, high in ((1, "0.68662841", "0.68662842"),
                              (2, "0.86509758", "0.86509760"),
                              (6, "1.24768662", "1.24768663"),
                              (white_cube, "1.04056083", "1.04056084")):
        assert Fraction(low)**3 < factor * critical_cube(right)
        assert factor * critical_cube(left) < Fraction(high)**3
    for count in range(1, 6):
        for widths in combinations_with_replacement(range(1, 9), count):
            mean = sum(1 - (1 - q)**width for width in widths)
            budget = peak * q * count**2 * sum(widths)
            assert mean**3 <= budget
            assert (mean**3 == budget) == all(width == 3 for width in widths)
    print("F3(1/2)^3 = 343/768 and the cyclic upper coefficient cubed is 343/384.")
    print("At half density, D^3=6 gives (343/128)^(1/3) and D=W gives a coefficient in (1.15839499, 1.15839500).")
    print("The conditional sparse-limit coefficient for D=W lies in (1.04056083, 1.04056084).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    bh_checker = Path(__file__).resolve().parents[2] / "erdos530" / "bh" / "check.py"
    bose_chowla = run_path(str(bh_checker))["bose_chowla"]
    check_seed_graphs()
    check_peeling()
    check_fibres(bose_chowla)
    check_six_site_obstruction(bose_chowla)
    check_constants()
    print("ALL PASS")
