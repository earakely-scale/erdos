"""Compare Lean's R = 32 allocation decoder with verify_k3.Table.P on the whole grid.

After lake build, run python3 -IB check_alloc32.py. Pass --emit-table to print the
Lean table generated from the published JSON. Requires NumPy for verify_k3.py.
"""

import argparse
import json
import subprocess
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
REFERENCE = HERE.parent / "upper-smaller-k3"
LEAN_TABLE = REPO / "ErdosSwarm/Erdos530Gap75/Alloc32Table.lean"
N = 512


def table_source(entries):
    lines = [
        "import ErdosSwarm.Erdos530Gap75.Alloc32Profile",
        "",
        "/-!",
        "# The R = 32 allocation table in integer ordinates",
        "",
        "Generated from `experiments/erdos530/upper-smaller-k3/allocations-32.json` by",
        "`experiments/erdos530/grid-certificate-75/check_alloc32.py --emit-table`.",
        "-/",
        "",
        "namespace ErdosSwarm.Erdos530Gap75",
        "",
        "namespace Alloc32Table",
    ]
    for idx, entry in enumerate(entries):
        shape = (f".radius {entry['rad']}" if "rad" in entry
                 else f".knots {entry['knots']}")
        lines.extend(["", f"def row{idx} : Alloc32Row :="])
        lines.append(f"  ⟨{entry['lo']}, {entry['hi']}, {shape}, #[")
        lines.extend("    #" + str(row) + "," for row in entry["heights"][:-1])
        lines.append("    #" + str(entry["heights"][-1]) + "]⟩")
    lines.extend(["", "end Alloc32Table", "", "open Alloc32Table in",
                  "/-- The published overlap entries, each with its twelve signed bands. -/",
                  "def alloc32Rows : List Alloc32Row :="])
    groups = [", ".join(f"row{i}" for i in range(k, min(k + 8, len(entries))))
              for k in range(0, len(entries), 8)]
    lines.append("  [" + ",\n   ".join(groups) + "]")
    lines.extend(["", "end ErdosSwarm.Erdos530Gap75", ""])
    return "\n".join(lines)


def crosscheck(table, band):
    # Use the compiled Lean definitions. Only the reference side reads heights from JSON.
    dump = subprocess.run(
        ["lake", "env", "lean", "--run", str(HERE / "DumpAlloc32.lean")],
        cwd=REPO, stdout=subprocess.PIPE, text=True,
    )
    if dump.returncode:
        raise SystemExit(f"Lean exited with status {dump.returncode}\n{dump.stdout[-2000:]}")
    lines = iter(dump.stdout.splitlines())
    displacements = range(-N, N + 1)
    bands = list(map(int, next(lines).split()))
    if bands != [band(d) for d in displacements]:
        raise ValueError("Lean and verify_k3 disagree on the signed displacement bands")

    # Both decoders use d only through its signed band (alloc32Num_congr_band in Lean).
    # Check every distinct height and every displacement-to-band map separately.
    count = 0
    for l in range(N + 1):
        seen = set()
        for _ in range(12):
            overlap, d, *actual = map(int, next(lines).split())
            b = band(d)
            if overlap != l or b in seen or len(actual) != l + 1:
                raise ValueError(f"invalid Lean output row for overlap {l}, offset {d}")
            seen.add(b)
            for i, value in enumerate(actual):
                expected = table.P(l, i, d)
                if value != expected:
                    raise ValueError(f"P({l}, {i}, {d}): Lean {value}, verify_k3 {expected}")
            count += len(actual)
        if seen != set(range(12)):
            raise ValueError(f"incomplete signed bands at overlap {l}")
    if next(lines, None) is not None:
        raise ValueError("unexpected extra Lean output")
    pairs = (N + 1) * (N + 2) // 2
    print(f"Band assignments agree at all {len(bands):,} displacements.")
    print(f"Height numerators agree at all {count:,} overlap/node/signed-band combinations.")
    print(f"Covered {pairs:,} overlap/node pairs and {pairs * len(bands):,} grid triples.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit-table", action="store_true", help="print Alloc32Table.lean")
    args = parser.parse_args()
    entries = json.loads((REFERENCE / "allocations-32.json").read_text())
    reference = run_path(str(REFERENCE / "verify_k3.py"))
    table = reference["Table"](entries, N)
    source = table_source(entries)
    if args.emit_table:
        print(source, end="")
        return
    if LEAN_TABLE.read_text() != source:
        raise ValueError("Alloc32Table.lean differs from the published table; regenerate with --emit-table")
    crosscheck(table, reference["band"])


if __name__ == "__main__":
    main()
