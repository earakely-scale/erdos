"""Exact finite checks for binary projections using the additive energy of the labels."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
binary = run_path(str(HERE / "check.py"))
quotient = binary["quotient"]
all_subset_images = binary["all_subset_images"]
weighted = run_path(str(HERE / "check_weighted_pairs.py"))


@cache
def exp_bounds(load):
    """Bracket exp(-load) by rational numbers, including loads beyond two."""
    exponent = 1
    while load > 2:
        load /= 2
        exponent *= 2
    lo, hi = binary["exp_minus_bounds"](load)
    assert lo > 0
    return lo**exponent, hi**exponent


def profile(points, size):
    counts = [0] * size
    for a, b in product(points, repeat=2):
        counts[a ^ b] += 1
    energy = sum(r*r for r in counts)
    assert sum(counts) == len(points)**2
    assert counts[0] == len(points) and energy <= len(points)**3
    return counts, energy


def check_occupancy(h, energy, target, hits, eta=None):
    if eta is None:
        eta = Fraction(energy, h**3)
    assert 0 < eta <= Fraction(energy, h**3) and target * eta <= 3*h
    load = Fraction(h, target) * (1 + eta**2 / 64)
    assert Fraction(target - hits, target) <= exp_bounds(load)[0]


def exhaustive_projections():
    """Check every one-direction map and a composed map to every eligible order."""
    energies = []
    chosen_images = []
    directions = endpoint_tests = finite_sets = 0
    for rank in range(5):
        size = 1 << rank
        maps = [all_subset_images([quotient(x, z) for x in range(size)])
                for z in range(1, size)]
        by_mask = []
        greedy = []
        for mask in range(1 << size):
            points = [x for x in range(size) if mask & (1 << x)]
            h = len(points)
            overlaps, energy = profile(points, size)
            by_mask.append(energy)
            if maps:
                next_images = [images[mask] for images in maps]
                for z, image in enumerate(next_images, 1):
                    k = image.bit_count()
                    assert 2*k == 2*h - overlaps[z]
                    assert energy <= energies[rank-1][image] + 4*(h-k)*h*h
                directions += len(maps)
                z = min(range(1, size), key=overlaps.__getitem__)
                assert z != 0 and overlaps[z] == min(overlaps)
                assert overlaps[z]*h*(size-h) + energy <= h**3
                greedy.append(next_images[z-1])
            if not h:
                continue
            finite_sets += 1
            # Above the input dimension zero-padding is injective. Below it,
            # retain the actual images under the successive selected directions.
            target = size
            while target * energy <= 3*h**4:
                check_occupancy(h, energy, target, h)
                endpoint_tests += 1
                target *= 2
            image = mask
            for r in range(rank, 0, -1):
                image = (greedy if r == rank else chosen_images[r])[image]
                target = 1 << (r-1)
                if target * energy <= 3*h**4:
                    check_occupancy(h, energy, target, image.bit_count())
                    endpoint_tests += 1
        chosen_images.append(greedy)
        energies.append(by_mask)
    print(f"All {finite_sets:,} nonempty binary subsets through dimension four: "
          f"{directions:,} one-direction energy and image checks (including empty inputs), "
          f"{endpoint_tests:,} composed projections or injections at eligible target sizes.")


def fold(points, size):
    counts, _ = profile(points, size)
    z = min(range(1, size), key=counts.__getitem__)
    result = {quotient(x, z) for x in points}
    assert 2 * len(result) + counts[z] == 2 * len(points)
    return result, z, counts[z]


def construction(points, rank, eta):
    size = 1 << rank
    h = len(points)
    _, energy = profile(points, size)
    assert 0 < eta <= Fraction(energy, h**3) <= 1
    v = 1
    while eta*v < 6*h:
        v *= 2
    assert 6*h <= eta*v < 12*h
    image = set(points)
    while size > v:
        image, _, _ = fold(image, size)
        size //= 2
    # Any extra dimensions in the intermediate space have zero coordinates.
    k = len(image)
    counts, retained_energy = profile(image, v)
    assert h-k <= Fraction(h*h, 2*v)
    assert 1-Fraction(k, v) <= exp_bounds(Fraction(h, v))[0]
    assert retained_energy + 4*(h-k)*h*h >= energy
    assert retained_energy >= Fraction(2, 3)*eta*h**3
    result, z, overlap = fold(image, v)
    assert counts[z] == overlap
    assert v * overlap <= (1-eta/2) * k*k
    p = Fraction(k, v)
    missed = 1 - Fraction(2*len(result), v)
    assert missed == 1 - 2*p + Fraction(overlap, v)
    assert missed <= (1-p)**2 - eta*p*p/2
    assert missed <= exp_bounds(Fraction(2*h, v) + eta*p*p/2)[0]
    assert eta*k*k/(4*v*h) >= eta**2/64
    size = v//2
    while True:
        if eta*size <= 3*h:
            check_occupancy(h, energy, size, len(result), eta)
        if size == 1:
            break
        result, _, _ = fold(result, size)
        size //= 2
    return v, k, overlap


def larger_examples():
    for rank in (12, 14):
        # Two subspaces whose sum fills the ambient space. Every direction
        # appears as a gap, including the one chosen for a lossy quotient.
        stride = 1 << (rank - (6 if rank == 12 else 7))
        size = 1 << rank
        points = set(range(256)) | set(range(0, size, stride))
        counts, energy = profile(points, size)
        assert min(counts) > 0
        eta = Fraction(energy, len(points)**3)
        v, k, overlap = construction(points, rank, eta)
        assert overlap > 0
        if rank == 14:
            assert v < size and k < len(points)
        print(f"Two subspaces in dimension {rank}: h={len(points)}, E={energy:,}, "
              f"intermediate size {v}, {k} retained labels, minimizing overlap {overlap}.")
    # Exercise an initial injection, a non-maximal energy parameter and m=1.
    construction({0}, 0, Fraction(1))
    construction({0, 1, 2}, 2, Fraction(1, 3))
    construction(set(range(16)), 4, Fraction(1))


def restriction_and_rounding():
    ambient, section = tuple(range(5)), (0, 1, 3, 4)
    ambient_labels = weighted["binary_labels"](ambient)
    section_labels = weighted["binary_labels"](section)
    assert len({ambient_labels[x] for x in section}) == 2
    assert len(set(section_labels.values())) == 4
    native_counts = Counter(a ^ b for a, b in product(section_labels.values(), repeat=2))
    assert sorted(native_counts.values()) == [4, 4, 4, 4]
    cubic_labels = {x: (x % 3) + 2*(x // 3) for x in section}
    true_sums = {}
    for x, y in combinations_with_replacement(section, 2):
        w = cubic_labels[x] ^ cubic_labels[y]
        assert true_sums.setdefault(x+y, w) == w
    assert profile(list(cubic_labels.values()), 4)[1] == 64
    assert Fraction(121, 6912) > Fraction(1, 64)
    lo_old, hi_old = exp_bounds(Fraction(1))
    lo_new, hi_new = exp_bounds(Fraction(65, 64))
    assert 161 < 256*(1-hi_old) <= 256*(1-lo_old) < 162
    assert 163 < 256*(1-hi_new) <= 256*(1-lo_new) < 164
    # A 13-digit proper binary cube has 8192 distinct labels filling a flat.
    # Use the certified coefficient enclosure from the accepted density note.
    c_lo, c_hi = Fraction(58454451428, 10**11), Fraction(58454451431, 10**11)
    assert 52**2 < c_lo*c_lo*8192 <= c_hi*c_hi*8192 < 53**2
    assert 53**2 < c_lo*c_lo*8320 <= c_hi*c_hi*8320 < 54**2
    print("The four-point restriction has E=64 and two inherited ambient classes. "
          "At h=m=256, e=1 raises the guaranteed occupancy from 162 to 164. "
          "At h=8192 the rounded coefficient bound rises from 53 to 54.")


def subspace_with_extra_directions():
    """Compare against the earlier finite-space vacancy formula at every dyadic scale."""
    def energy(core, extra):
        return core**3 + 6*extra*core + 3*extra**2 - 2*extra

    for core in (1, 2, 4, 8, 16):
        for extra in range(5):
            points = set(range(core)) | {core << i for i in range(extra)}
            assert profile(points, core << extra)[1] == energy(core, extra)

    q, extra = 256, 12
    core = q*q
    h, ambient = core + extra, core << extra
    eta = Fraction(energy(core, extra), h**3)
    old_missed = (1 - Fraction(h, ambient)) ** (ambient//core)
    assert 161 < q*(1-old_missed) < 162
    lo, hi = exp_bounds(Fraction(h, core) * (1 + eta**2/64))
    assert 163 < q*(1-hi) <= q*(1-lo) < 164
    assert q//2 <= 128 and Fraction(h, 2*q) < 129
    print("A 16-dimensional subspace with 12 independent extra points: "
          "the earlier finite-space formula gives 162 after optimizing the scale; "
          "the energy bound gives 164 at q=256.")


if __name__ == "__main__":
    exhaustive_projections()
    larger_examples()
    restriction_and_rounding()
    subspace_with_extra_directions()
