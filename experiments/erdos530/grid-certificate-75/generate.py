"""Propose block witnesses for the R = 32 coupled-shift grid. Requires NumPy and SciPy."""

import argparse
import json
from functools import lru_cache
from pathlib import Path
from runpy import run_path

import numpy as np

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / "upper-smaller-k3"
prior = run_path(str(PRIOR / "check.py"))
grid = prior["Grid"](32)
HEIGHT = 2**14
MASS_UNIT = 4096
POT_UNIT = 65536
KERNEL_DEN = prior["DEN"]
WEIGHTS = prior["WEIGHTS"]
BROAD = np.r_[WEIGHTS[:0:-1], WEIGHTS].copy()
BROAD[len(WEIGHTS) - 1] -= 4 * KERNEL_DEN
OFFSETS = np.arange(-111, 112)
BANDS = prior["BAND"][1:-1]
MASS_NUM, MASS_DEN = 3099999, 100000
BOUND_DEN = 4 * POT_UNIT**2 * MASS_DEN
# This also clears the paper's 32.004. The verifier compares against 32.002.
TARGET = (320041 * BOUND_DEN) // 10000


class Profiles:
    def __init__(self, entry):
        profile = prior["Allocation"](entry)
        self.lo, self.hi, self.radius = profile.lo, profile.hi, profile.radius
        extrema = prior["interval_extrema"]
        self.minima = [extrema(profile.physical, np.minimum)]
        self.maxima = [profile.maximum]
        if self.radius is not None:
            self.minima.append(profile.minimum)
            self.maxima.append(extrema(profile.other, np.maximum))
        self.common = profile.physical[:, -1]

    def extreme(self, x0, x1, y0, y1, lower):
        """Bound the height at distances x, y from the two overlap endpoints."""
        tables = self.minima if lower else self.maxima
        if self.radius is None:
            return tables[0][BANDS, np.clip(x0, 0, self.hi), np.clip(x1, 0, self.hi)]
        r = self.radius
        combine, neutral = (np.minimum, HEIGHT) if lower else (np.maximum, 0)
        left = tables[0][BANDS, np.clip(x0, 0, r), np.clip(x1, 0, r)]
        right = tables[1][BANDS, np.clip(y0, 0, r), np.clip(y1, 0, r)]
        value = np.where(x0 < r, left, neutral)
        value = combine(value, np.where(y0 < r, right, neutral))
        return combine(value, np.where((x1 >= r) & (y1 >= r), self.common[BANDS], neutral))

    def scores(self, a, b, c, d):
        own = self.extreme(a, b, c, d, True).astype(np.int64)
        partner = self.extreme(c - OFFSETS, d - OFFSETS, a + OFFSETS, b + OFFSETS, False)
        heights = np.where(OFFSETS > d, 2 * HEIGHT, HEIGHT + own - partner)
        z = (2 * 6997 * WEIGHTS[abs(OFFSETS)] * heights) // (1000 * KERNEL_DEN)
        keep = (a + OFFSETS >= 0) & (b + OFFSETS <= 512)
        return OFFSETS[keep], z[keep]


class Witness:
    def __init__(self, center, offsets, scores):
        z = np.zeros(513)
        z[center + offsets] = scores / POT_UNIT
        fitted = grid.propose(z[None, :])[0] / prior["CHARGE"]
        # The seven box vectors are all induced by one mass vector.
        self.bins = np.rint(MASS_UNIT * np.r_[fitted[:512].reshape(64, 8).mean(axis=1),
                                               fitted[-1]]).astype(np.int64)
        if np.any(self.bins < 0) or np.any(self.bins > MASS_UNIT):
            raise ArithmeticError("fitted masses outside the certificate range")
        masses = np.r_[np.repeat(self.bins[:64], 8), self.bins[-1]]
        broad = np.convolve(masses, BROAD, mode="same")
        potential = ((POT_UNIT // MASS_UNIT) * broad) // KERNEL_DEN
        # Maximize the dual bound in the level for this center.
        costs = np.sort(potential / POT_UNIT + z)
        levels = (4 * (MASS_NUM / MASS_DEN) + np.cumsum(costs)) / np.arange(1, 514)
        self.level = round(POT_UNIT * float(min(levels)))
        if not 0 < self.level < 2 * POT_UNIT:
            raise ArithmeticError("fitted level outside the certificate range")
        self.x = np.maximum(0, self.level - potential)
        # Keep the quadratic energy in unbounded integers.
        norm = sum(int(x) * int(y) for x, y in zip(masses, broad))
        cost = (4 * (POT_UNIT // MASS_UNIT)**2 * norm + KERNEL_DEN-1) // KERNEL_DEN
        self.base = (8 * MASS_NUM * POT_UNIT * self.level
                     - MASS_DEN * (cost + int(self.x @ self.x)))
        self.center = center

    def bound(self, a, b, offsets, z):
        local = np.minimum.reduce([self.x[i + offsets] for i in range(a, b + 1)])
        y = np.maximum(0, local - z)
        return self.base + MASS_DEN * (int(local @ local) - int(y @ y))


def generate(entries, verbose):
    witnesses, rows = [], []
    closest_for = [[] for _ in range(513)]
    for entry in entries:
        profile = Profiles(entry)
        blocks = []
        def split(a, b, c, d):
            # Intersect the rectangle with lo <= i + k <= hi.
            a, b = max(a, profile.lo - d), min(b, profile.hi - c)
            c, d = max(c, profile.lo - b), min(d, profile.hi - a)
            if b < a or d < c:
                return
            center = (a + b) // 2
            offsets, z = profile.scores(a, b, c, d)
            # Try witnesses recently useful near this center before fitting a new one.
            if b - a <= 48:
                ids = dict.fromkeys(idx for i in (center, a, b) for idx in closest_for[i])
                for idx in ids:
                    if witnesses[idx].bound(a, b, offsets, z) > TARGET:
                        blocks.append([a, b, c, d, idx])
                        return
                trial = Witness(center, offsets, z)
                if trial.bound(a, b, offsets, z) > TARGET:
                    idx = len(witnesses)
                    witnesses.append(trial)
                    for i in range(max(0, a - 12), min(512, b + 12) + 1):
                        closest_for[i] = ([idx] + closest_for[i])[:14]
                    blocks.append([a, b, c, d, idx])
                    return
            if a == b and c == d:
                raise ArithmeticError(f"uncovered singleton i={a}, l={a+c}")
            if a < b and (profile.hi - profile.lo <= 16 or 8 * (b - a) >= d - c):
                mid = (a + b) // 2
                split(a, mid, c, d)
                split(mid + 1, b, c, d)
            else:
                mid = (c + d) // 2
                split(a, b, c, mid)
                split(a, b, mid + 1, d)
        split(0, profile.hi, 0, profile.hi)
        rows.append(blocks)
        if verbose:
            print(f"overlaps {profile.lo}..{profile.hi}: {len(blocks)} blocks, "
                  f"{len(witnesses)} witnesses so far", flush=True)
    return compact(witnesses, rows, entries)


def compact(witnesses, rows, entries):
    """Reuse a small subset of the fitted witnesses across allocation rows."""
    centers = np.array([w.center for w in witnesses])
    xs = np.stack([w.x for w in witnesses])
    if any(abs(w.base) >= 2**62 for w in witnesses):
        raise ArithmeticError("witness base outside the int64 compacting range")
    bases = np.array([w.base for w in witnesses], dtype=np.int64)

    @lru_cache(maxsize=128)
    def nearby(a, b):
        ids = np.flatnonzero((centers >= a-48) & (centers <= b+48))
        ts = OFFSETS[(a + OFFSETS >= 0) & (b + OFFSETS <= 512)]
        local = np.minimum.reduce([xs[ids[:, None], i+ts] for i in range(a, b+1)])
        return ids, local, (local * local).sum(axis=1)

    blocks = []
    options = []
    covers = [set() for _ in witnesses]
    for entry, group in zip(entries, rows):
        profile = Profiles(entry)
        for block in group:
            a, b, c, d, original = block
            _, z = profile.scores(a, b, c, d)
            ids, local, squares = nearby(a, b)
            residual = np.maximum(0, local-z)
            # The saving is at most 223*(2*POT_UNIT)^2 and remains below
            # 2^59 after multiplying by MASS_DEN.
            bounds = bases[ids] + MASS_DEN * (squares - (residual*residual).sum(axis=1))
            passing = ids[bounds > TARGET].tolist()
            if original not in passing:
                raise ArithmeticError("original witness missing from compacting pass")
            for idx in passing:
                covers[idx].add(len(blocks))
            blocks.append(block)
            options.append(passing)

    selected = []
    covered = 0
    while covered < len(blocks):
        best = max(range(len(covers)), key=lambda i: len(covers[i]))
        affected = list(covers[best])
        if not affected:
            raise ArithmeticError("witness selection left a block uncovered")
        for bid in affected:
            blocks[bid][-1] = len(selected)
            for idx in options[bid]:
                covers[idx].remove(bid)
        covered += len(affected)
        selected.append(witnesses[best])
    return {"witnesses": [[w.level, w.bins.tolist()] for w in selected], "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, default=HERE / "row.json")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    entries = json.loads((PRIOR / "allocations-32.json").read_text())
    cert = generate(entries, args.verbose)
    # One witness or allocation row per line makes data changes easy to locate.
    def lines(items):
        return ",\n".join(json.dumps(x, separators=(",", ":")) for x in items)

    output = ('{"witnesses":[\n' + lines(cert["witnesses"])
              + '\n],"rows":[\n' + lines(cert["rows"]) + '\n]}\n')
    args.output.write_text(output, encoding="ascii")
    print(f"{len(cert['witnesses'])} witnesses, {sum(map(len, cert['rows']))} blocks, "
          f"{args.output.stat().st_size} bytes")


if __name__ == "__main__":
    main()
