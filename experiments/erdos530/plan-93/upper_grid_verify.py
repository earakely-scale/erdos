"""Verify the expanded upper-grid certificate against full edge-shift maxima."""

import argparse
from itertools import groupby
from pathlib import Path

import numpy as np

import batch_verify as verify
import combined
import combined_replay as replay
import sample as ref
import sample_lookup as lookup


def tent(width, weight):
    offsets = np.arange(1 - width, width, dtype=np.int64)
    return weight * (width - np.abs(offsets)), ref.C.WEIGHT_UNIT * width**2


def direct_cost(record, row, steps, tents):
    """Use direct integer dot products at each node, including the trial and final tents."""
    unit = ref.C.CHARGE_UNIT
    radius = ref.C.WIDTH - 1
    n, i = record.n, record.i
    assert radius <= i <= n - radius
    rhs = np.full(n + 1, unit, dtype=np.int64)
    rhs[i - radius:i + radius + 1] -= 8 * row
    charges = np.full_like(rhs, unit)
    for kernel, den in steps:
        broad = np.correlate(charges, kernel, mode="same") // den
        residual = rhs - broad - ref.C.DIAGONAL * charges // ref.C.WEIGHT_UNIT
        charges = np.maximum(0, charges + 3 * residual // 2)
        assert charges.max() <= 5 * unit
    for cut in record.cuts:
        charges[cut - ref.C.WIDTH:cut + ref.C.WIDTH + 1] = unit
    broad = sum(np.correlate(charges, kernel, mode="same") // den for kernel, den in tents)
    short = np.maximum(0, rhs - broad)
    return int(np.sum(ref.C.DIAGONAL * charges * (broad + len(tents)) + ref.C.WEIGHT_UNIT * short**2))


def check_length(n, records, expected, weights, steps, tents):
    groups = verify.check_centers(records, expected)
    verify.check_coverage(groups)
    oracle_rows = {}
    tightest = None
    limit = combined.limit(n)
    for (_, i), group in groups.items():
        # In local_row the source enters only through this clipped depth.
        depth = min(i, n - i, ref.C.DEPTH)
        for r in group:
            key = depth, r.lo, r.hi
            if key not in oracle_rows:
                oracle_rows[key] = ref.local_row(n, i, r.lo, r.hi)
            row = oracle_rows[key]
            if not np.array_equal(row, lookup.assemble_py(n, i, r.segments())):
                raise ValueError(f"clipped and full-maximum rows differ at {r.spec()}")
            cost = direct_cost(r, row, steps, tents)
            if cost != combined.fast_cost(n, i, row, r.cuts):
                raise ValueError(f"direct and generator costs disagree at {r.spec()}")
            if cost > limit:
                raise ValueError(f"cost {cost} exceeds {limit} at {r.spec()}")
            if tightest is None or cost > tightest[0]:
                tightest = cost, r, row
    cost, record, row = tightest
    if replay.scalar_cost(record, row, weights) != cost:
        raise ValueError(f"scalar replay disagrees at {record.spec()}")
    slack = limit - cost
    print(f"n={n} centers={len(groups)} intervals={len(records)} "
          f"least_slack={slack} at {record.spec()} cost={cost}", flush=True)
    return len(groups), len(records), len(groups) * len(replay.edge_shifts(n)), slack, record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("records", type=Path)
    args = parser.parse_args()
    combined.check_bounds()
    weights = replay.scalar_kernel()
    assert weights == combined.WEIGHTS.tolist()
    trial = tent(ref.C.TRIAL_WIDTH, ref.C.BROAD_WEIGHT)
    steps = [trial] * 10 + [(np.array(weights, dtype=np.int64), 2**32)] * 2
    tents = [tent(k, w) for k, w in ref.C.WINDOWS]
    lengths = range(1024, 1537, 8)
    expected = verify.expected_centers(set(lengths), set())
    center_count = interval_count = pair_count = 0
    minimum = None
    with args.records.open() as source:
        records = (combined.Record.parse(line) for line in source)
        for n, (actual, block) in zip(lengths, groupby(records, lambda r: r.n), strict=True):
            if actual != n:
                raise ValueError(f"expected length {n}, read {actual}")
            centers = {key: cuts for key, cuts in expected.items() if key[0] == n}
            count, intervals, pairs, slack, record = check_length(n, list(block), centers, weights,
                                                                 steps, tents)
            center_count += count
            interval_count += intervals
            pair_count += pairs
            if minimum is None or slack < minimum[0]:
                minimum = slack, record
    print(f"verified {len(lengths)} lengths, {center_count} centers, {interval_count} intervals, "
          f"{pair_count} center-shift pairs; minimum slack {minimum[0]} at {minimum[1].spec()}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
