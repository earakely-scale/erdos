"""Generate box witnesses and peak intervals for the R=32 grid in the 77/78 plan."""

import argparse
import json
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from runpy import run_path

import numpy as np
from numpy.lib.stride_tricks import sliding_window_view


HERE = Path(__file__).resolve().parent
prior = run_path(str(HERE.parent / "upper-smaller-k2" / "verify.py"))
BOX_SCALE = 1024
POT_SCALE = 6000 * BOX_SCALE
DIAG = 43200
MASS_NUM = 3099999
MASS_DEN = 100000
DEN = MASS_DEN * 6000 * DIAG * BOX_SCALE**2
TARGET = Fraction(32017, 1000)  # Leave 0.002 above the required bound.
LAST_PEAK = 217


@lru_cache(maxsize=None)
def propose(i, placements):
    """Fit the broad box sums of the accepted solver, storing one ordinate per eight rows."""
    center = prior["Center"](32, i)
    uniform = np.full(769, 31 / 769)
    masses = []
    for direction, p in placements:
        scores = center.block_scores(direction, p, p) / 2**24
        masses.append(prior["suggest"](scores, uniform, 31))
    mass = np.mean(masses, axis=0)
    bins = np.rint(BOX_SCALE * prior["boxes"](mass).reshape(111, 8).mean(axis=1))
    heights = np.repeat(bins.astype(np.int64), 8)
    broad = 7 * prior["window_sums"](heights, 120) / POT_SCALE
    free = (center.weights == 0) & (mass > 1e-8)
    level = round(POT_SCALE * float(np.median((broad + 7.2 * mass)[free])))
    return {"level": level, "boxes": bins.astype(int).tolist()}


class CenterGroup:
    def __init__(self, first, last):
        self.first = first
        self.last = last
        self.offsets = np.arange(max(-119, -first), min(119, 768 - last) + 1)
        self.weights = prior["grid_weights"](self.offsets)
        self.f = prior["Center"](32, last).f

    def prepare(self, witness):
        level = witness["level"]
        bins = witness["boxes"]
        if not (0 < level < 2 * POT_SCALE and all(0 <= h < 65536 for h in bins)):
            raise ValueError("witness outside integer bounds")
        h = np.repeat(np.array(bins, dtype=np.int64), 8)
        x = np.maximum(0, level - 7 * prior["window_sums"](h, 120))
        windows = sliding_window_view(x, self.last - self.first + 1)
        local = windows.min(axis=1)[self.first + self.offsets]
        # Dot products below fit int64: 769*(2*POT_SCALE)^2 < 2^57.
        # The common denominator and the final comparison use Python integers.
        cost = 7 * DIAG * int(h @ h) + int(x @ x) - int(local @ local)
        base = 2 * MASS_NUM * level * DIAG * BOX_SCALE - MASS_DEN * cost
        return base, local

    def scores(self, direction, lo, hi):
        least = lo + direction * self.offsets
        greatest = hi + direction * self.offsets
        prof = prior["left_profile"](np.maximum(least - 2, 0))
        coefficient = np.where(greatest < 0, 24000, 12000 + self.f - prof)
        # Reduced 7999 * 2^24 / (1000 * 6000 * 24000). The largest numerator
        # is 16381952 * 44040 * 24000 < 2^54.
        dyadic = (16381952 * self.weights * coefficient) // 17578125
        return (375 * dyadic) // 1024  # floor(POT_SCALE * dyadic / 2^24)

    def cover(self, witnesses):
        prepared = [self.prepare(w) for w in witnesses]
        blocks = {}
        weakest = None
        for name, direction in (("left", -1), ("right", 1)):
            intervals = []
            lo = 0
            while lo <= LAST_PEAK:
                def margin(hi, base, local):
                    residual = np.maximum(0, local - self.scores(direction, lo, hi))
                    return base - MASS_DEN * int(residual @ residual)

                # Increasing hi can only decrease the block score at every node.
                # Take the longest consecutive interval any one witness certifies.
                end = lo - 1
                for index, (base, local) in enumerate(prepared):
                    passed, failed = lo - 1, LAST_PEAK + 1
                    while passed + 1 < failed:
                        mid = (passed + failed) // 2
                        if margin(mid, base, local) * TARGET.denominator > DEN * TARGET.numerator:
                            passed = mid
                        else:
                            failed = mid
                    if passed > end:
                        end, chosen = passed, index
                if end < lo:
                    return None, (direction, lo)
                value = margin(end, *prepared[chosen])
                weakest = value if weakest is None else min(weakest, value)
                intervals.append([end, chosen])
                lo = end + 1
            blocks[name] = intervals
        return ({"centers": [self.first, self.last], "witnesses": witnesses, **blocks},
                weakest), None


def generate(first, last):
    group = CenterGroup(first, last)
    mid = (first + last) // 2
    if mid < 96:
        placements = ((1, mid),)  # rightward profile based at the left host endpoint
    elif mid < 133:
        placements = ((1, LAST_PEAK),)  # zero profile throughout the kernel support
    else:
        placements = ((-1, 50), (1, 50))
    witnesses = [propose(mid, placements)]
    while True:
        result, failure = group.cover(witnesses)
        if result is not None:
            yield result
            return
        if first != last:
            yield from generate(first, mid)
            yield from generate(mid + 1, last)
            return
        extra = propose(mid, (failure,))
        if extra in witnesses:
            raise ArithmeticError(f"uncovered singleton at center {mid}, peak {failure}")
        witnesses.append(extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?", default=HERE / "row.json")
    args = parser.parse_args()
    groups, bounds = zip(*generate(0, 384))
    # One record per line also keeps comparisons of regenerated files local.
    records = ",\n".join(json.dumps(g, separators=(",", ":")) for g in groups)
    args.output.write_text("[\n" + records + "\n]\n", encoding="ascii")
    print(f"{len(groups)} center intervals, {sum(len(g['witnesses']) for g in groups)} box witnesses")
    print(f"{sum(len(g['left']) + len(g['right']) for g in groups)} peak intervals, both orientations")
    print(f"least certified value {Fraction(min(bounds), DEN)}")
    print(f"wrote {args.output.name} ({args.output.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
