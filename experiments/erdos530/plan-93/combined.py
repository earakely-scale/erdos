"""Generate greedy edge-shift intervals for the four combined-decoder samples.

Usage: python3 -B combined.py OUTPUT.txt
The output uses the index-based n:i:lo:hi[:cut,...] format of sample.py.
"""

import argparse
from dataclasses import dataclass
from math import floor
from pathlib import Path

import numpy as np

import sample as ref
import sample_lookup as lookup

C = ref.C
SCALE = 2**32
RADIUS = C.WIDTH - 1
SAMPLES = ((288, 0, ()), (768, 0, (384,)), (1000, 500, ()), (1536, 768, (1152, 384)))
# broad_height is a Fraction in physical mesh units. Floor the sum once at each offset.
WEIGHTS = np.array([int(SCALE * C.broad_height(abs(r)) // C.MESH)
                    for r in range(-RADIUS, RADIUS + 1)], dtype=np.int64)


@dataclass(frozen=True)
class Record:
    n: int
    i: int
    lo: int
    hi: int
    cuts: tuple[int, ...]

    def segments(self):
        return lookup.segments(self.n, self.lo, self.hi)

    def spec(self):
        cuts = ":" + ",".join(map(str, self.cuts)) if self.cuts else ""
        return f"{self.n}:{self.i}:{self.lo}:{self.hi}{cuts}"

    @classmethod
    def parse(cls, line):
        n, i, lo, hi, *rest = line.split(":")
        if len(rest) > 1:
            raise ValueError(f"invalid record {line!r}")
        cuts = tuple(map(int, rest[0].split(","))) if rest else ()
        return cls(int(n), int(i), int(lo), int(hi), cuts)


def limit(n):
    return floor((n - C.MESH * C.BETA) * C.DIAGONAL * C.CHARGE_UNIT**2)


def check_bounds():
    C.self_check()
    cap = 5 * C.CHARGE_UNIT
    assert C.CHARGE_UNIT == 8 * (2*C.PAY_UNIT)
    assert int(WEIGHTS.min()) >= 0
    assert cap * int(WEIGHTS.sum()) < SCALE * 2**19 < 2**63
    for k, w in (*C.WINDOWS, (C.TRIAL_WIDTH, C.BROAD_WEIGHT)):
        overlap = k*k*cap
        den = C.WEIGHT_UNIT*k*k
        assert overlap*w*den < 2**ref.S  # the ceiling reciprocal gives the exact floor
        assert overlap*ref.recip(k, w) < 2**96
    broad = cap * C.BROAD_WEIGHT // C.WEIGHT_UNIT
    assert broad + len(C.WINDOWS) < 2**20
    max_entry = C.DIAGONAL*cap*(broad+len(C.WINDOWS)) + C.WEIGHT_UNIT*C.CHARGE_UNIT**2
    assert (2*C.CAP+1)*max_entry < 2**63 < 2**96-1


def fast_cost(n, i, row, cuts):
    """Fast, unpacked integer decoder used by the search."""
    rhs = np.full(n + 1, C.CHARGE_UNIT, dtype=np.int64)
    left, right = max(0, i - RADIUS), min(n, i + RADIUS) + 1
    rhs[left:right] -= 8 * row[left-i+RADIUS:right-i+RADIUS]
    c = np.full_like(rhs, C.CHARGE_UNIT)
    for iteration in range(12):
        if iteration < 10:
            broad = C.potential_floor(c[None, :], trial=True)[0]
        else:
            # "full" keeps the alignment even when n+1 is shorter than the stencil.
            broad = np.convolve(c, WEIGHTS)[RADIUS:RADIUS+n+1] // SCALE
        residual = rhs - broad - C.DIAGONAL * c // C.WEIGHT_UNIT
        c = np.maximum(0, c + 3 * residual // 2)
        assert c.max() <= 5 * C.CHARGE_UNIT
    for cut in cuts:
        c[cut-C.WIDTH:cut+C.WIDTH+1] = C.CHARGE_UNIT
    broad = C.potential_floor(c[None, :])[0]
    short = np.maximum(0, rhs - broad)
    return int((C.DIAGONAL * c * (broad + len(C.WINDOWS)) + C.WEIGHT_UNIT * short**2).sum())


def greedy(n, i, cuts):
    """At the first uncovered shift, choose the farthest passing right endpoint."""
    last = ref.nshifts(n) - 1
    bound = limit(n)
    lo = 0
    while lo <= last:
        # A wider interval can change the decoded charges. Scanning from the right
        # needs no monotonicity assumption on the resulting integer costs.
        previous = None
        for hi in range(last, lo - 1, -1):
            record = Record(n, i, lo, hi, cuts)
            row = lookup.assemble_py(n, i, record.segments())
            if previous is not None and np.array_equal(row, previous):
                continue  # identical to the last failed candidate
            if fast_cost(n, i, row, cuts) <= bound:
                yield record
                lo = hi + 1
                break
            previous = row
        else:
            raise ValueError(f"no certified interval starts at index {lo} for {(n, i, cuts)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    check_bounds()
    specs = []
    for n, i, cuts in SAMPLES:
        records = list(greedy(n, i, cuts))
        specs.extend(r.spec() for r in records)
        print(f"n={n} i={i} cuts={cuts} records={len(records)} shifts={ref.nshifts(n)}", flush=True)
    args.output.write_text("\n".join(specs) + "\n")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
