"""Measure the accepted upper-slope grid and emit individual Lean timing samples."""

import argparse
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from time import monotonic

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "upper-slope"))
import grid


def measure():
    certify = grid.certify
    blocks = entries = shifts = stretch = coupled = 0
    by_length = Counter()
    smallest = None
    start = monotonic()

    def counted(n, intervals, cuts=()):
        nonlocal blocks, entries, shifts, stretch, coupled, smallest
        gaps = certify(n, intervals, cuts)
        passed = sum(gap >= grid.BETA for gap in gaps)
        blocks += passed
        entries += passed * (n + 1)
        shifts += passed * (2 * n + 3)
        stretch += passed if cuts else 0
        by_length[(n // 400) * 400] += passed
        for (lo, hi), gap in zip(intervals, gaps, strict=True):
            if gap < grid.BETA:
                continue
            support = min(n, hi + grid.SPAN - 1) - max(0, lo - grid.SPAN + 1) + 1
            coupled += support > n - 2 * grid.EDGE
            candidate = (gap, n, lo, hi)
            if smallest is None or candidate < smallest:
                smallest = candidate
        return gaps

    grid.certify = counted
    try:
        grid.check()
    finally:
        grid.certify = certify
    assert blocks == 40380 and stretch == 1861
    print(f"{entries:,} charge coordinates, {shifts:,} full convolution coefficients")
    print(f"{3 * entries:,} bytes at three bytes per charge (before indexing)")
    print(f"{coupled:,} blocks where a shift can meet both pulses")
    print("witnesses by 400-node length band", sorted(by_length.items()))
    gap, n, lo, hi = smallest
    print(f"smallest gain above beta: {gap-grid.BETA} at n={n}, centers {lo}..{hi}")
    print(f"{monotonic() - start:.2f} seconds for the Python grid replay")


def witness(n, lo, hi, extra_cuts=()):
    if not (grid.MESH <= n <= 2 * grid.CAP and 0 <= lo <= hi <= n // 2 and n - lo <= grid.CAP):
        raise ValueError("sample outside the reflected clipped domain")
    if extra_cuts and lo != hi:
        raise ValueError("stretching needs a singleton center")
    if any(not 2 * grid.SPAN <= cut <= n - 2 * grid.SPAN for cut in extra_cuts):
        raise ValueError("each proposed cut needs two kernel widths on both sides")
    cuts = []
    if lo == hi and n - lo == grid.CAP:
        cuts.append(lo + grid.CAP // 2)
        if lo == grid.CAP:
            cuts.append(lo - grid.CAP // 2)
    for cut in extra_cuts:
        if cut not in cuts:
            cuts.append(cut)
    potential = grid.potential
    charges = None

    def capture(c):
        nonlocal charges
        # certify's last potential call checks the final, corrected witness.
        charges = c
        return potential(c)

    grid.potential = capture
    try:
        gap, = grid.certify(n, [(lo, hi)], cuts)
    finally:
        grid.potential = potential
    assert gap >= grid.BETA and charges is not None
    assert np.all((0 <= charges[0]) & (charges[0] <= 4 * grid.UNIT))
    return charges[0], cuts, gap


def emit_sample(n, lo, hi, output, extra_cuts):
    charges, cuts, gap = witness(n, lo, hi, extra_cuts)
    packed = 0
    for c in reversed(charges):
        packed = (packed << 20) + int(c)
    text = (HERE / "Replay.lean").read_text()
    text += f"\ndef sampleCharges : Nat := 0x{packed:x}\n"
    check = f"checkRow {n} {lo} {hi} sampleCharges"
    for cut in extra_cuts:
        check = f"({check} && atCut {n} {lo} {hi} {cut} (charge sampleCharges))"
    text += (f"set_option profiler true in\n"
             f"theorem sampleRow : {check} = true := by\n"
             f"  decide +kernel\n#print axioms sampleRow\n")
    output.write_text(text)
    print(f"n={n}, centers {lo}..{hi}, cuts {cuts}, certified gain {gap}")


def shoulders():
    """Truncate the published charges and test all 1,861 extensible singletons."""
    counts = Counter()
    minima = {}
    first_failure = {}
    for i in range(grid.CAP + 1):
        n = grid.CAP + i
        original, cuts, _ = witness(n, i, i)
        j = np.arange(n + 1, dtype=np.int64)
        distance = abs(j - i)
        near_feature = np.minimum.reduce((j, n - j, distance))
        active = slice(max(0, i - grid.SPAN + 1), min(n, i + grid.SPAN - 1) + 1)
        base = grid.EDGE_DEN * grid.kernel(distance)
        boost = max(0, grid.EDGE-i-1)**2 * grid.transfer(distance)
        local = grid.MESH * grid.UNIT * (base + boost) // (2 * grid.EDGE_DEN)
        diagonal = int(grid.kernel(np.int64(0)))
        for radius in (300, 480):
            c = np.where(near_feature <= radius, original, grid.UNIT)
            deficit = np.maximum(0, grid.DEN * grid.UNIT - grid.potential(c[None, :])[0] - local)
            c += (deficit + diagonal - 1) // diagonal
            value = grid.potential(c[None, :])[0]
            assert np.all(c <= 4 * grid.UNIT) and np.all(value + local >= grid.DEN * grid.UNIT)
            assert np.all(c[near_feature > radius + grid.SPAN - 1] == grid.UNIT)
            for cut in cuts:
                assert np.all(c[cut-grid.SPAN:cut+grid.SPAN+1] == grid.UNIT)
            energy = sum(map(int, c * value))
            price = grid.shift_price(grid.transfer(distance[active]), c[active], n)
            gain = Fraction(n, grid.MESH) - Fraction(energy, grid.MESH*grid.DEN*grid.UNIT**2) - price
            if gain >= grid.BETA:
                counts[radius] += 1
            elif radius not in first_failure:
                first_failure[radius] = i
            if radius not in minima or gain < minima[radius][0]:
                minima[radius] = gain, i
    for radius, (gain, i) in minima.items():
        print(f"radius {radius}: {counts[radius]}/{grid.CAP+1} pass, "
              f"minimum gain {gain} at left arm {i}, first failure {first_failure.get(radius)}")


def check_direct_blocks(by_length):
    """Subdivide blocks of at most 32 centers until they pass the integer checks."""
    count = entries = covered = 0
    for n, centers in sorted(by_length.items()):
        first, last = min(centers), max(centers)
        blocks = [(lo, min(lo + 31, last)) for lo in range(first, last + 1, 32)]
        while blocks:
            blocks = [(lo, hi) for lo, hi in blocks if not centers.isdisjoint(range(lo, hi + 1))]
            if not blocks:
                break
            children = []
            for (lo, hi), gain in zip(blocks, grid.certify(n, blocks), strict=True):
                if gain >= grid.BETA:
                    count += 1
                    entries += n + 1
                    covered += sum(i in centers for i in range(lo, hi + 1))
                else:
                    assert lo < hi, (n, lo, gain)
                    mid = (lo + hi) // 2
                    children.extend(((lo, mid), (mid + 1, hi)))
            blocks = children
    assert covered == sum(map(len, by_length.values()))
    return count, entries


def shorter_cuts():
    """Test shorter stretching bases and count exactly which clipped pairs they cover."""
    both = 1160
    candidates = (912, 1000, 1100, 1160, 1280, 1400, 1520, 1600, 1720, grid.CAP)
    # A whole transfer support cannot meet both endpoint pulses on these rows.
    assert min(candidates) > 2 * grid.SPAN + 2 * grid.EDGE + 3
    gain, = grid.certify(2 * both, [(both, both)], [both // 2, both + both // 2])
    assert gain >= grid.BETA
    print(f"two-cut base ({both}, {both}), gain {gain}")
    nodes = 2 * both + 1
    histogram = Counter()
    right_caps = []
    for a in range(both):
        for b in candidates:
            if b < a:
                continue
            gain, = grid.certify(a + b, [(a, a)], [a + b // 2])
            if gain >= grid.BETA:
                right_caps.append(b)
                histogram[b] += 1
                nodes += a + b + 1
                break
        else:
            raise AssertionError(f"no passing right cut for left arm {a}")

    direct = from_right = from_both = 0
    direct_by_length = defaultdict(set)
    for a in range(grid.CAP + 1):
        for b in range(max(a, grid.MESH - a), grid.CAP + 1):
            if (a + b) % grid.STRIDE != 0:
                continue
            if a >= both:
                from_both += 1
            elif b >= right_caps[a]:
                from_right += 1
            else:
                direct += 1
                direct_by_length[a + b].add(a)
    assert direct + from_right + from_both == 426981
    print("first passing right cap by number of left arms", sorted(histogram.items()))
    print(f"{len(right_caps) + 1:,} bases, {nodes:,} charge coordinates")
    print(f"{from_both:,} pairs from the two-cut base, {from_right:,} from the one-cut bases, "
          f"{direct:,} still to cover directly")
    blocks, entries = check_direct_blocks(direct_by_length)
    print(f"direct checks passed with {blocks:,} blocks and {entries:,} coordinates")
    print(f"combined: {len(right_caps) + 1 + blocks:,} witnesses and {nodes + entries:,} coordinates")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sample", nargs=3, type=int, metavar=("N", "LO", "HI"))
    mode.add_argument("--shoulders", action="store_true", help="test charge localization at all cuts")
    mode.add_argument("--cuts", action="store_true", help="test shorter stretching bases and count coverage")
    parser.add_argument("--cut", action="append", type=int, default=[], help="add a cut to a singleton sample")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if args.sample:
        if args.output is None:
            parser.error("--sample needs --output FILE.lean")
        emit_sample(*args.sample, args.output, args.cut)
    else:
        if args.output is not None or args.cut:
            parser.error("--output and --cut require --sample")
        if args.shoulders:
            shoulders()
        elif args.cuts:
            shorter_cuts()
        else:
            measure()


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
