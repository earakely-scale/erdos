"""Emit Lean kernel timing samples that reconstruct the charges from the stored profiles."""

import argparse
import json
import random
from pathlib import Path

import numpy as np

from rows import BOTH, HERE, decode
from verify import KERNEL, case_recipe, check_shapes, coverage, literal_coefficients


def packed(values):
    digits = "".join(f"{int(x):024x}" for x in reversed(values)).lstrip("0")
    return "0x" + (digits or "0")


def tables(p):
    d = [abs(x-185) for x in range(371)]
    k = [5*186**2*(x == 0) + 11*max(0, 186-x) for x in d]
    b = [min(79, max(0, 186-x)) for x in d]
    pulse = [min(82, 84-x)**2 for x in range(84)]
    shapes = [k, b, [x*x for x in b], pulse, pulse[::-1],
              [x*x for x in pulse], [x*x for x in pulse[::-1]]]
    text = ["open Grid94Replay", "def shapes : Shapes := ⟨" + ",\n".join(map(packed, shapes)) + "⟩"]
    text.append("def mergedProfile : Nat → Nat")
    for i, values in enumerate(p["merged"]):
        text.append(f"  | {i} => {packed(values)}")
    text.append("  | _ => 0")
    ends = p["end"]
    vals = [ends, ends[::-1], p["center"]]
    text.append("def profiles : Profiles := ⟨" + ",\n".join(map(packed, vals)) + ", mergedProfile⟩")
    return "\n".join(text)


def all_rows(data):
    yield (2*BOTH, BOTH, BOTH, data["both"], BOTH+BOTH//2, BOTH//2)
    for a, (b, steps) in enumerate(data["rays"]):
        yield (a+b, a, a, steps, a+b//2, 0)
    for a, steps in enumerate(data["boundary"]):
        yield (a+1860, a, a, steps, a+930, a-930 if a == 1860 else 0)
    for n, lo, hi, steps in data["blocks"]:
        yield (n, lo, hi, steps, 0, 0)


def write_sample(path, profiles, rows, batch_size):
    parts = [(HERE/"Packed.lean").read_text(), tables(profiles),
             "set_option maxRecDepth 64000\nset_option maxHeartbeats 80000000"]
    for i in range(0, len(rows), batch_size):
        batch = rows[i:i+batch_size]
        codes = []
        for row in reversed(batch):
            n, lo, hi, steps, cut1, cut2 = row
            mode = int(cut1 > 0) + int(cut2 > 0)
            right = lo+(n-lo)//2 if mode else 0
            left = lo//2 if mode == 2 else 0
            if (not 0 <= n < 4096 or not 0 <= lo < 2048 or not 0 <= hi-lo < 32
                    or not 0 <= steps < 64 or (cut1, cut2) != (right, left)):
                raise ValueError(f"not a 36-bit midpoint-cut record: {row}")
            code = n | (lo << 12) | ((hi-lo) << 23) | (steps << 28) | (mode << 34)
            codes.append(f"{code:09x}")
        name = f"shard{i//batch_size}"
        parts.append(f"set_option profiler true in\ntheorem {name} : "
                     f"replay shapes profiles {len(batch)} 0x{''.join(codes)} = true "
                     f":= by decide +kernel\n#print axioms {name}")
    path.write_text("\n\n".join(parts) + "\n")


def compare_case(output, data, n, i):
    lo, hi, steps, cuts = case_recipe(data, n, i)
    c = decode(data["profiles"], n, lo, hi, steps, cuts)
    pot = np.convolve(c, KERNEL)[185:185+n+1]
    energy = sum(int(x)*int(y) for x, y in zip(c, pot, strict=True))
    scores = literal_coefficients(n, lo, hi, c)
    args = (n, lo, hi, steps, *(list(cuts)+[0, 0])[:2])
    expected = [packed(c), packed(pot), str(energy), packed(scores[::-1])]
    source = [(HERE/"Packed.lean").read_text(), tables(data["profiles"]),
              (HERE/"Compare.lean.in").read_text(),
              "set_option profiler true in\ntheorem compareCase : compareValues shapes profiles "
              + " ".join(map(str, args)) + "\n  " + "\n  ".join(expected)
              + " = true := by decide +kernel\n#print axioms compareCase"]
    output.write_text("\n\n".join(source) + "\n")
    print(f"Compare all {n+1} charges and potentials, their energy and all {len(scores)} shift numerators")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--data", type=Path, default=HERE/"rows.json")
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--row", nargs=6, type=int, action="append",
                      metavar=("N","LO","HI","STEPS","CUT1","CUT2"))
    mode.add_argument("--compare", nargs=2, type=int, metavar=("N", "I"),
                      help="compare packed charges, potentials, energy and all shifts with Python")
    mode.add_argument("--sample", type=int, metavar="COUNT",
                      help="fixed-seed sample of COUNT distinct records")
    cli.add_argument("--batch-size", type=int, default=128)
    cli.add_argument("--per-file", type=int, default=0, metavar="ROWS",
                     help="write separate Lean files of at most ROWS records in OUTPUT/")
    args = cli.parse_args()
    if args.batch_size < 1:
        cli.error("--batch-size must be positive")
    data = json.loads(args.data.read_text())
    check_shapes(data)
    coverage(data)
    if args.compare:
        if args.per_file:
            cli.error("--compare writes a single Lean file")
        compare_case(args.output, data, *args.compare)
        return
    rows = list(all_rows(data))
    if args.row:
        rows = args.row
    if args.sample is not None:
        rows = random.Random(53094).sample(rows, args.sample)
    if args.per_file:
        if args.per_file < 1:
            cli.error("--per-file must be positive")
        args.output.mkdir(parents=True, exist_ok=True)
        for i in range(0, len(rows), args.per_file):
            path = args.output / f"Rows{i//args.per_file:03d}.lean"
            write_sample(path, data["profiles"], rows[i:i+args.per_file], args.batch_size)
    else:
        write_sample(args.output, data["profiles"], rows, args.batch_size)
    print(f"{len(rows):,} row checks, at most {args.batch_size} per theorem")


if __name__ == "__main__":
    main()
