"""Check the maximum binary additive energy by exhaustive enumeration."""

from itertools import product
from pathlib import Path
from runpy import run_path


def maximum_energy(h):
    """Evaluate the recurrence for a nonnegative cardinality."""
    energy = 0
    while h > 0:
        block_size = 1 << (h.bit_length() - 1)
        remainder = h - block_size
        energy += block_size**3 + 6 * block_size * remainder**2
        h = remainder
    return energy


def pair_energy(points, space_size):
    counts = [0] * space_size
    for a, b in product(points, repeat=2):
        counts[a ^ b] += 1
    return sum(n * n for n in counts)


def compress(mask, fibres):
    """Each (lower, upper) pair consists of the membership bits for one fibre."""
    for lower, upper in fibres:
        if mask & upper and not (mask & lower):
            mask ^= lower | upper
    return mask


def check_dimension(dimension):
    space_size = 1 << dimension
    energies = []
    word_sums = []
    maxima = [-1] * (space_size + 1)
    for mask in range(1 << space_size):
        points = [x for x in range(space_size) if mask & (1 << x)]
        energy = pair_energy(points, space_size)
        energies.append(energy)
        word_sums.append(sum(points))
        maxima[len(points)] = max(maxima[len(points)], energy)

    for h, observed in enumerate(maxima):
        prefix = (1 << h) - 1
        # Any first three entries determine the fourth, including repeated entries.
        triples = sum((a ^ b ^ c) < h for a, b, c in product(range(h), repeat=3))
        assert observed == energies[prefix] == triples == maximum_energy(h)
        assert observed <= h**3
        assert (observed == h**3) == (h == 0 or h.bit_count() == 1)

    directions = []
    for z in range(1, space_size):
        fibres = [(1 << x, 1 << (x ^ z)) for x in range(space_size) if x < (x ^ z)]
        directions.append(fibres)

    strict_gains = 0
    for mask, energy in enumerate(energies):
        changed = False
        for fibres in directions:
            after = compress(mask, fibres)
            assert after.bit_count() == mask.bit_count()
            assert energy <= energies[after]
            if after != mask:
                assert word_sums[after] < word_sums[mask]
                changed = True
            strict_gains += energy < energies[after]
        assert (not changed) == (mask == (1 << mask.bit_count()) - 1)

    return len(energies), len(energies) * len(directions), strict_gains, maxima


def check_power_neighbors():
    for exponent in range(513):
        size = 1 << exponent
        # Delete one point of a subspace, or adjoin one point from another coset.
        punctured = (size - 1)**2 + (size - 1) * (size - 2)**2
        enlarged = (size + 1)**2 + (size - 1) * size**2 + size * 2**2
        assert maximum_energy(size - 1) == punctured
        assert maximum_energy(size) == size**3
        assert maximum_energy(size + 1) == enlarged
    print("Powers of two through 2^512 and both neighbors agree with direct overlap counts.")


def check_real_examples():
    # The accepted checker verifies all equal sums (including doubles) and can
    # independently enumerate the ordered real sextuples.
    weighted = run_path(str(Path(__file__).with_name("check_weighted_pairs.py")))
    digit_points = (0, 1, 3, 4, 9, 10, 12, 13)
    for h, expected in ((6, 168), (7, 289)):
        points = digit_points[:h]
        labels = {point: word for word, point in enumerate(points)}
        total, energy = weighted["check_intrinsic"](points, labels, expand=True)
        assert total == expected
        assert energy == pair_energy(range(h), 8) == maximum_energy(h)
        if h == 7:
            gaps, sums = weighted["multiplicities"](points)
            by_label_sum = [0] * 8
            for a, b in product(points, repeat=2):
                by_label_sum[labels[a] ^ labels[b]] += gaps[a - b] * sums[a + b]
            assert by_label_sum == [49, 36, 36, 32, 36, 32, 32, 36]
        print(f"{h} labelled real points give T = {total}, E = F({h}) = {energy}.")


if __name__ == "__main__":
    subset_count = compression_count = gain_count = 0
    for d in range(5):
        subsets, compressions, gains, maxima = check_dimension(d)
        print(f"Dimension {d} maxima by cardinality = {maxima}")
        subset_count += subsets
        compression_count += compressions
        gain_count += gains
    print(f"{subset_count:,} subsets, {compression_count:,} directional compressions, "
          f"{gain_count:,} strict energy gains.")
    check_power_neighbors()
    check_real_examples()
