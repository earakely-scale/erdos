"""Independent integer replay of row.json. Requires only the Python standard library."""

import argparse
import json
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
HEIGHTS = (1000, 650, 463, 330, 228, 146, 77, 16, 0)
BOX_UNIT = 1024
POT_UNIT = 6000 * BOX_UNIT
DYADIC = 2**24
MASS_DEN = 10**5
MASS_NUM = 31 * MASS_DEN - 1
DIAG = 43200
BOUND_DEN = MASS_DEN * 6000 * DIAG * BOX_UNIT**2
TARGET = Fraction(32) + Fraction(15, 1000)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def profile(distance):
    """12000 times the left profile at a nonnegative mesh distance."""
    if distance >= 96:
        return 0
    k, r = divmod(distance, 12)
    return (12 - r) * HEIGHTS[k] + r * HEIGHTS[k + 1]


def kernel(distance):
    """6000 times the grid kernel, including the spike at distance zero."""
    return 7 * max(0, 120 - abs(distance)) + (DIAG if distance == 0 else 0)


def prepare(witness, first, last, offsets):
    heights = witness["boxes"]
    level = witness["level"]
    require(len(heights) == 111 and all(type(h) is int and 0 <= h < 65536 for h in heights),
            "expected 111 unsigned 16-bit box heights")
    require(type(level) is int and 0 < level < 2 * POT_UNIT, "invalid level")

    # At j=8k+r the length-120 box sum interpolates its values at 8k and
    # 8(k+1). The last node, j=768, takes only the left term.
    knots = [sum(heights[k:k + 15]) for k in range(97)] + [0]
    x = []
    for j in range(769):
        k, r = divmod(j, 8)
        box_sum = (8 - r) * knots[k] + r * knots[k + 1]
        x.append(max(0, level - 7 * box_sum))
    local = [min(x[first + t:last + t + 1]) for t in offsets]
    box_norm = 8 * sum(h * h for h in heights)
    residual = sum(y * y for y in x) - sum(y * y for y in local)
    base = 2 * MASS_NUM * DIAG * BOX_UNIT * level - MASS_DEN * (7 * DIAG * box_norm + residual)
    return base, local


def replay(groups):
    envelope = [profile(max(0, r - 2)) for r in range(99)]
    score_den = 1000 * 6000 * 2 * 12000
    next_center = 0
    witness_count = block_count = peak_count = 0
    weakest = None
    for group in groups:
        first, last = group["centers"]
        require(type(first) is int and type(last) is int and first == next_center
                and first <= last <= 384, "center intervals must partition 0..384")
        next_center = last + 1
        offsets = range(max(-119, -first), min(119, 768 - last) + 1)
        weights = [7999 * DYADIC * kernel(t) for t in offsets]
        f = min(profile(min(j, 768 - j)) for j in range(max(0, first - 1), last + 2))
        prepared = [prepare(w, first, last, offsets) for w in group["witnesses"]]
        witness_count += len(prepared)
        for name, direction in (("left", -1), ("right", 1)):
            signed = [direction * t for t in offsets]
            start = 0
            for end, index in group[name]:
                require(type(end) is int and start <= end <= 217, "invalid peak interval")
                require(type(index) is int and 0 <= index < len(prepared), "missing witness")
                base, local = prepared[index]
                residual = 0
                for t, y, w in zip(signed, local, weights):
                    if end + t < 0:
                        coefficient = 24000
                    else:
                        coefficient = 12000 + f - envelope[min(98, max(0, start + t))]
                    floor_score = w * coefficient // score_den
                    z = POT_UNIT * floor_score // DYADIC
                    residual += max(0, y - z)**2
                numerator = base - MASS_DEN * residual
                where = (first, last, name, start, end, index)
                require(numerator * TARGET.denominator > TARGET.numerator * BOUND_DEN,
                        f"insufficient bound at {where}: {Fraction(numerator, BOUND_DEN)}")
                if weakest is None or numerator < weakest[0]:
                    weakest = numerator, where
                peak_count += (last - first + 1) * (end - start + 1)
                block_count += 1
                start = end + 1
            require(start == 218, "peak intervals must cover 0..217 in each orientation")
    require(next_center == 385, "incomplete center coverage")
    require(peak_count == 385 * 2 * 218, "incomplete peak coverage")
    return Fraction(weakest[0], BOUND_DEN), weakest[1], witness_count, block_count, peak_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?", default=HERE / "row.json")
    args = parser.parse_args()
    groups = json.loads(args.certificate.read_text(encoding="ascii"))
    bound, where, witnesses, blocks, peaks = replay(groups)
    print(f"{len(groups)} center intervals, {witnesses} witnesses, {blocks} peak intervals")
    print(f"{peaks} half-grid placements including the zero-profile tail, 769 centers by reflection")
    print(f"least lower bound {bound}, at {where}")
    print(f"excess over 32 + 15/1000 is {bound - TARGET}")


if __name__ == "__main__":
    main()
