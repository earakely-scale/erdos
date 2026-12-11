"""Verify the greedy records and emit a standalone Lean kernel replay.

Usage: python3 -B combined_replay.py OUT.lean [--specs combined-specs.txt]
       python3 -B combined_replay.py OUT.lean --reference-timing
       python3 -B combined_replay.py OUT.lean --shared-tables
       python3 -B combined_replay.py WORDS.lean --shared-tables words
The timing run uses the accepted lookup-specs.txt workload and its theorem mix.
"""

import argparse
from itertools import accumulate, groupby
from math import lcm
from operator import mul
from pathlib import Path

import numpy as np

import combined
import sample as ref
import sample_lookup as lookup

C = ref.C
HERE = Path(__file__).resolve().parent


def scalar_kernel():
    """Construct dyadic coefficients with one common integer denominator."""
    den = lcm(*(C.WEIGHT_UNIT * k*k for k, _ in C.WINDOWS))
    result = []
    for offset in range(1-C.WIDTH, C.WIDTH):
        num = sum(w * max(0, k-abs(offset)) * (den // (C.WEIGHT_UNIT * k*k))
                  for k, w in C.WINDOWS)
        result.append((num << 32) // den)
    return result


def box_sums(values, k):
    """Full convolution with k ones, using zero extension on both sides."""
    prefix = [0, *accumulate(values)]
    padded = [0] * (k-1) + prefix + [prefix[-1]] * (k-1)
    return [right-left for left, right in zip(padded, padded[k:])]


def scalar_tent(c, k, w):
    full = box_sums(box_sums(c, k), k)
    den = C.WEIGHT_UNIT * k*k
    return [w * v // den for v in full[k-1:k-1+len(c)]]


def scalar_cost(record, row, weights):
    """Python integers, ordinary node lists, box sums and direct dot products."""
    n, i = record.n, record.i
    radius = C.WIDTH - 1
    rhs = [C.CHARGE_UNIT - (8 * int(row[j-i+radius]) if abs(j-i) <= radius else 0)
           for j in range(n+1)]
    c = [C.CHARGE_UNIT] * (n+1)
    for iteration in range(12):
        if iteration < 10:
            p = scalar_tent(c, C.TRIAL_WIDTH, C.BROAD_WEIGHT)
        else:
            padded = [0]*radius + c + [0]*radius
            p = [sum(map(mul, weights, padded[j:j+len(weights)])) >> 32 for j in range(n+1)]
        c = [max(0, x + 3 * (b-y-C.DIAGONAL*x//C.WEIGHT_UNIT) // 2)
             for x, y, b in zip(c, p, rhs, strict=True)]
        assert max(c) <= 5 * C.CHARGE_UNIT
    for cut in record.cuts:
        assert C.WIDTH <= cut <= n-C.WIDTH and abs(cut-i) >= 2*C.WIDTH
        c[cut-C.WIDTH:cut+C.WIDTH+1] = [C.CHARGE_UNIT] * (2*C.WIDTH+1)
    pots = zip(*(scalar_tent(c, k, w) for k, w in C.WINDOWS), strict=True)
    return sum(C.DIAGONAL*x*(p+len(C.WINDOWS)) + C.WEIGHT_UNIT*max(0, b-p)**2
               for x, b, p in zip(c, rhs, map(sum, pots), strict=True))


def edge_shifts(n):
    return [s for s in range(n+1) if s <= 327 or s > n-327]


def check_coverage(records):
    key = lambda r: (r.n, r.i, r.cuts)
    groups = [(sample, list(group)) for sample, group in groupby(records, key)]
    assert tuple(sample for sample, _ in groups) == combined.SAMPLES, "centers or cuts changed"
    for (n, i, _), group in groups:
        expected = edge_shifts(n)
        start = 0
        for r in group:
            assert start == r.lo <= r.hi < len(expected), f"index gap or overlap at {r.spec()}"
            actual = [s for a, b in r.segments() for s in range(a, b+1)]
            assert actual == expected[r.lo:r.hi+1], f"incorrect shift segments at {r.spec()}"
            start = r.hi + 1
        assert start == len(expected), f"missing final shifts for {(n, i)}"
        print(f"n={n} i={i} records={len(group)} shifts={start} "
              f"split records={sum(len(r.segments()) == 2 for r in group)}")
    return groups


def checked_row(record):
    oracle = ref.local_row(record.n, record.i, record.lo, record.hi)
    clipped = lookup.assemble_py(record.n, record.i, record.segments())
    assert np.array_equal(clipped, oracle), f"clipped row disagrees with full max at {record.spec()}"
    return oracle


def regressions():
    # Endpoints here are physical shifts. At n=768 they differ from shift indices.
    tests = ((288, 100, 0, 36, 65, 688, 785), (768, 0, 647, 649, 120, 835, 847))
    rows = []
    for n, i, a, b, node, correct, endpoints_only in tests:
        shifts = edge_shifts(n)
        r = combined.Record(n, i, shifts.index(a), shifts.index(b), ())
        assert r.segments() == [(a, b)]
        row = checked_row(r)
        offset = node-i
        radius = abs(offset)
        k = int(C.HEIGHT[radius])
        own = int(C.PAY[radius, min(i, n-i, C.DEPTH)])
        ends = [s+offset for s in (a, b)]
        worst_end = max(int(C.PAY[radius, min(x, n-x, C.DEPTH)]) if 0 <= x <= n else -k
                        for x in ends)
        assert min(2*k, k+own-worst_end) == endpoints_only
        assert int(row[offset+combined.RADIUS]) == correct
        print(f"clipping n={n} i={i} shifts=[{a},{b}] node={node} "
              f"local={correct} endpoint-only={endpoints_only}")
        rows.append((r, row, None))
    return rows


def emit_lean(output, entries, groups, timing):
    left, right, center, heights = lookup.table_rows()
    lines = [
        "import ErdosSwarm.Erdos530Gap93.CombinedDecoder",
        "namespace CombinedSample93",
        "open ErdosSwarm.Erdos530Gap78 (forceN)",
        "open ErdosSwarm.Erdos530Gap94.GridCheck (low ones positiveDiff)",
        "open ErdosSwarm.Erdos530Gap93.CombinedDecoder",
        f"def payTable : Nat := 0x{lookup.pack_lanes(C.PAY.flat, 16):x}",
        f"def hTable : Nat := 0x{lookup.pack_lanes(C.HEIGHT, 20):x}",
        lookup.LOOKUP,
    ]

    def tent(k, w):
        return f"(0x{ref.tent(k):x}, {ref.recip(k, w)})"

    lines += ["def tables : Tables where",
              f"  trial := {tent(C.TRIAL_WIDTH, C.BROAD_WEIGHT)}",
              f"  combined := 0x{ref.pack(combined.WEIGHTS):x}",
              "  finalTents := [" + ", ".join(tent(k, w) for k, w in C.WINDOWS) + "]",
              f"def krow : Nat := 0x{ref.pack(heights):x}",
              "theorem krow_ok : krow = tabK := by decide +kernel"]
    if not timing:
        lines.append("theorem tables_ok : tables = tableSpec := by decide +kernel")

    seen = set()

    def table_row(name, idx, values, spec):
        label = f"{name}{idx}"
        if label not in seen:
            seen.add(label)
            lines.append(f"def {label} : Nat := 0x{ref.pack(values(idx)):x}")
            if not timing:
                lines.append(f"theorem {label}_ok : {label} = {spec} {idx} := by decide +kernel")
        return label

    for idx, (r, row, cost) in enumerate(entries):
        sd = min(C.DEPTH, r.i, r.n-r.i)
        crow = table_row("crow", sd, center, "tabC")
        segs = []
        for a, b in r.segments():
            lrow = table_row("lrow", min(326, a), left, "tabL")
            rrow = table_row("rrow", min(326, r.n-b), right, "tabR")
            segs.append(f"({lrow}, {rrow}, segMask {r.n} {a} {b})")
        assembled = f"(assemble (ones 383) krow {crow} [{', '.join(segs)}])"
        lines.append(f"def oracleRow{idx} : Nat := 0x{ref.pack(row):x}")
        if not timing:
            lines.append(f"theorem row{idx}_eq : {assembled} = oracleRow{idx} := by decide +kernel")
        if cost is not None:
            expr = f"cost tables {r.n} {r.i} {assembled} {list(r.cuts)}"
            lines += [f"def scalarCost{idx} : Nat := {cost}",
                      f"theorem cost{idx}_eq : {expr} = scalarCost{idx} := by decide +kernel",
                      f"theorem check{idx} : {expr} ≤ limit {r.n} := by decide +kernel"]
    if groups:
        lines += ["def expand (segs : List (Nat × Nat)) : List Nat :=",
                  "  segs.flatMap fun (a, b) => List.range' a (b+1-a)",
                  "def edgeShifts (n : Nat) : List Nat :=",
                  "  (List.range (n+1)).filter fun s => decide (s ≤ 327 ∨ n < s+327)"]
        for (n, _, _), group in groups:
            segments = [f"({a}, {b})" for r in group for a, b in r.segments()]
            lines += [f"theorem cover{n} : expand [{', '.join(segments)}] = edgeShifts {n} "
                      ":= by decide +kernel",
                      f"theorem limit{n}_eq : limit {n} = {combined.limit(n)} := by decide +kernel"]
        lines += ["#print axioms tables_ok", "#print axioms cost0_eq",
                  "#print axioms check0", "#print axioms cover1536"]
    lines.append("end CombinedSample93\n")
    output.write_text("\n".join(lines))


def emit_shared_tables(output, entries):
    """Check scalar costs using the root library's certified table words."""
    lines = [
        "import ErdosSwarm.Erdos530Gap93.ReplayTables",
        "namespace SharedSample93",
        "open ErdosSwarm.Erdos530Gap93.CombinedDecoder",
        "open ErdosSwarm.Erdos530Gap93.ReplayTables",
    ]
    for idx, (record, oracle, expected) in enumerate(entries):
        segments = ", ".join(f"({a}, {b})" for a, b in record.segments())
        row = f"row {record.n} {record.i} [{segments}]"
        if expected is None:
            lines.append(f"example : {row} = 0x{ref.pack(oracle):x} := by decide +kernel")
        else:
            cost = f"cost decoder {record.n} {record.i} ({row}) {list(record.cuts)}"
            lines.append(f"theorem cost{idx} : {cost} = {expected} := by decide +kernel")
            lines.append(f"example : {cost} ≤ limit {record.n} := cost{idx}.trans_le (by decide +kernel)")
    lines.append("end SharedSample93\n")
    output.write_text("\n".join(lines))


def emit_table_words(output):
    """Compare every library lookup word with its Python packed value."""
    left, right, center, height = lookup.table_rows()
    words = [("heightWord", ref.pack(height))]
    for name, make_row, count in [
        ("centerWord", center, 136), ("leftWord", left, 327), ("rightWord", right, 327)
    ]:
        words.extend((f"{name} {i}", ref.pack(make_row(i))) for i in range(count))
    with output.open("w") as out:
        out.write("import ErdosSwarm.Erdos530Gap93.ReplayTables\n")
        out.write("open ErdosSwarm.Erdos530Gap93.ReplayTables\n")
        for start in range(0, len(words), 8):
            block = words[start:start+8]
            names = ", ".join(name for name, _ in block)
            values = ", ".join(hex(value) for _, value in block)
            out.write(f"example : [{names}] = [{values}] := by decide +kernel\n")
    print(f"{len(words)} packed table words written to {output}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args_group = parser.add_mutually_exclusive_group()
    args_group.add_argument("--specs", type=Path, default=HERE / "combined-specs.txt")
    args_group.add_argument("--reference-timing", action="store_true")
    parser.add_argument("--shared-tables", nargs="?", const="costs", choices=("costs", "words"),
                        help="check scalar costs or all packed words against the library tables")
    args = parser.parse_args()
    if args.shared_tables == "words":
        emit_table_words(args.output)
        return
    path = HERE / "lookup-specs.txt" if args.reference_timing else args.specs
    combined.check_bounds()
    records = [combined.Record.parse(s) for s in path.read_text().splitlines()]
    groups = [] if args.reference_timing else check_coverage(records)
    weights = scalar_kernel()
    assert weights == combined.WEIGHTS.tolist()
    entries = []
    for r in records:
        row = checked_row(r)
        cost = scalar_cost(r, row, weights)
        assert cost == combined.fast_cost(r.n, r.i, row, r.cuts), r.spec()
        assert cost <= combined.limit(r.n), f"failed cost at {r.spec()}: {cost}"
        entries.append((r, row, cost))
    for (n, i, _), _group in groups:
        slack = min(combined.limit(n) - p for r, _, p in entries if (r.n, r.i) == (n, i))
        print(f"n={n} i={i} least integer slack={slack}")
    if not args.reference_timing:
        entries.extend(regressions())
    if args.shared_tables:
        emit_shared_tables(args.output, entries)
    else:
        emit_lean(args.output, entries, groups, args.reference_timing)
    print(f"{len(records)} scalar costs checked; Lean replay written to {args.output}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
