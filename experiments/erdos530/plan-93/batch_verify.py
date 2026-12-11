"""Independently check records written by batch.py.

Usage: python3 -B batch_verify.py RECORDS.txt [--length N ...] [--center N:I ...]
                                  [--scalar-every K] [--self-test]

The checks share no code with batch.py's center enumeration or interval search.
1. Centers and cuts. The expected centers come from a loop over all arm pairs
   a ≤ b ≤ 768, kept when 288 ≤ a + b and (8 | a + b or b = 768), as in `EdgeRows`.
   Each center gets the cut a + 384 when b = 768, then a - 384 when a = 768. The record
   groups must list exactly these centers, in increasing (n, i), with exactly these
   cuts. Every cut is at least 384 from the center and its reset window
   [cut - 192, cut + 192] lies inside [0, n].
2. Coverage. For every center the intervals start at index 0, are consecutive with
   lo ≤ hi, and end at the last index of the edge-shift list
   [s ≤ n : s ≤ 327 or s > n - 327]. The physical shifts of each record's segments are
   exactly its slice of that list.
3. Cost. Every row is the full-maximum oracle sample.local_row, which takes the
   maximum over every individual shift, and must equal the clipped lookup
   sample_lookup.assemble_py that the Lean replay uses. Its integer cost
   combined.fast_cost must be at most combined.limit(n). The independent Python-integer
   scalar replay combined_replay.scalar_cost must give the same cost on the least-slack
   record of every center and on every K-th record.
--self-test also checks that the verifier rejects a removed interval, a wrong cut,
a missing center, overlapping intervals and a cost above the limit.
"""

import argparse
import time
from pathlib import Path

import numpy as np

import combined
import combined_replay as replay
import sample as ref
import sample_lookup as lookup


def expected_centers(lengths, extra):
    """{(n, i): cuts} for the selected lengths and single centers."""
    out = {}
    for a in range(769):
        for b in range(a, 769):
            n = a + b
            if n < 288 or not (n % 8 == 0 or b == 768):
                continue
            if n in lengths or (n, a) in extra:
                cuts = ([a + 384] if b == 768 else []) + ([a - 384] if a == 768 else [])
                out[(n, a)] = tuple(cuts)
    missing = set(extra) - set(out)
    assert not missing, f"not EdgeRows centers: {sorted(missing)}"
    return out


def check_centers(records, expected):
    groups = {}
    order = []
    for r in records:
        key = (r.n, r.i)
        if not order or order[-1] != key:
            assert key not in groups, f"center {key} appears in two blocks"
            order.append(key)
            groups[key] = []
        groups[key].append(r)
    assert order == sorted(order), "centers are not in increasing (n, i) order"
    assert set(order) == set(expected), (
        f"centers differ: missing {sorted(set(expected) - set(order))[:5]}, "
        f"extra {sorted(set(order) - set(expected))[:5]}")
    for key, group in groups.items():
        cuts = expected[key]
        n, i = key
        for r in group:
            assert r.cuts == cuts, f"wrong cuts {r.cuts} at {r.spec()}, expected {cuts}"
        for cut in cuts:
            assert abs(cut - i) >= 384 and 192 <= cut <= n - 192, f"bad cut {cut} at {key}"
    return groups


def check_coverage(groups):
    for (n, _), group in groups.items():
        shifts = replay.edge_shifts(n)
        start = 0
        for r in group:
            assert start == r.lo <= r.hi < len(shifts), f"index gap or overlap at {r.spec()}"
            actual = [s for a, b in r.segments() for s in range(a, b + 1)]
            assert actual == shifts[r.lo:r.hi + 1], f"incorrect shift segments at {r.spec()}"
            start = r.hi + 1
        assert start == len(shifts), f"missing final shifts for {(n, group[0].i)}"


def check_costs(groups, scalar_every, weights):
    report = []
    count = 0
    scalar_count = 0
    for (n, i), group in groups.items():
        limit = combined.limit(n)
        costs = []
        for r in group:
            row = ref.local_row(n, i, r.lo, r.hi)
            clipped = lookup.assemble_py(n, i, r.segments())
            assert np.array_equal(row, clipped), f"clipped row differs from the oracle at {r.spec()}"
            cost = combined.fast_cost(n, i, row, r.cuts)
            assert cost <= limit, f"cost {cost} above limit {limit} at {r.spec()}"
            costs.append((cost, r, row))
        worst = max(range(len(costs)), key=lambda k: costs[k][0])
        for k, (cost, r, row) in enumerate(costs):
            if k == worst or (scalar_every and (count + k) % scalar_every == 0):
                assert replay.scalar_cost(r, row, weights) == cost, f"scalar cost differs at {r.spec()}"
                scalar_count += 1
        count += len(group)
        report.append((n, i, len(group), limit - costs[worst][0], group[-1].hi + 1,
                       sum(len(r.segments()) == 2 for r in group)))
    return report, count, scalar_count


def verify(records, expected, scalar_every, weights):
    groups = check_centers(records, expected)
    check_coverage(groups)
    return check_costs(groups, scalar_every, weights)


def expect_failure(label, records, expected, weights, needle):
    try:
        verify(records, expected, 0, weights)
    except AssertionError as error:
        assert needle in str(error), f"{label}: unexpected failure {error}"
        print(f"self-test {label}: rejected ({error})")
        return
    raise AssertionError(f"self-test {label}: accepted a bad record list")


def self_test(records, expected, weights):
    # Self-tests use the first center with cuts, or the first center otherwise.
    keys = [(r.n, r.i) for r in records]
    target = next((k for k in keys if expected[k]), keys[0])
    block = [k for k, key in enumerate(keys) if key == target]
    assert len(block) >= 3, "self-test needs a center with at least three records"
    mid = block[len(block) // 2]

    removed = records[:mid] + records[mid + 1:]
    expect_failure("removed interval", removed, expected, weights, "index gap or overlap")

    n, i = target
    bad_cuts = tuple(c + 1 for c in expected[target]) or (i + 384,)
    wrong = [combined.Record(r.n, r.i, r.lo, r.hi, bad_cuts) if (r.n, r.i) == target else r
             for r in records]
    expect_failure("wrong cut", wrong, expected, weights, "wrong cuts")

    no_center = [r for r in records if (r.n, r.i) != target]
    expect_failure("missing center", no_center, expected, weights, "centers differ")

    r = records[mid]
    overlap = list(records)
    overlap[mid] = combined.Record(r.n, r.i, r.lo - 1, r.hi, r.cuts)
    expect_failure("overlapping interval", overlap, expected, weights, "index gap or overlap")

    # Merge one record into its successor's interval only if that fails the cost test.
    for k in block[:-1]:
        a, b = records[k], records[k + 1]
        if b.hi > a.hi:
            merged = combined.Record(a.n, a.i, a.lo, b.hi, a.cuts)
            row = ref.local_row(a.n, a.i, merged.lo, merged.hi)
            if combined.fast_cost(a.n, a.i, row, a.cuts) > combined.limit(a.n):
                joined = records[:k] + [merged] + records[k + 2:]
                expect_failure("cost above limit", joined, expected, weights, "above limit")
                break
    else:
        raise AssertionError("self-test found no failing merged interval")


def parse_center(text):
    n, i = map(int, text.split(":"))
    return n, i


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("records", type=Path)
    parser.add_argument("--length", type=int, action="append", default=[])
    parser.add_argument("--center", type=parse_center, action="append", default=[])
    parser.add_argument("--scalar-every", type=int, default=50)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    combined.check_bounds()
    weights = replay.scalar_kernel()
    assert weights == combined.WEIGHTS.tolist()
    records = [combined.Record.parse(s) for s in args.records.read_text().splitlines()]
    expected = expected_centers(set(args.length), set(args.center))
    start = time.perf_counter()
    report, count, scalar_count = verify(records, expected, args.scalar_every, weights)
    seconds = time.perf_counter() - start
    for n in sorted({x[0] for x in report}):
        rows = [x for x in report if x[0] == n]
        cuts = sorted({records_cuts for records_cuts in
                       (expected[(n, x[1])] for x in rows) if records_cuts})
        print(f"n={n} centers={len(rows)} i={rows[0][1]}..{rows[-1][1]} "
              f"shifts per center={sorted({x[4] for x in rows})} "
              f"records={sum(x[2] for x in rows)} split={sum(x[5] for x in rows)} "
              f"min_slack={min(x[3] for x in rows)} cut lists={cuts}")
    print(f"verified {count} records ({scalar_count} with the scalar replay) in {seconds:.1f} s")
    if args.self_test:
        self_test(records, expected, weights)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
