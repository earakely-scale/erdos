"""Emit row.json as the Lean shards ErdosSwarm/Erdos530Gap78/GridData78/C00.lean, ….

Standard library only; uses emit_lean.py (the mirror of gridCheck78) beside this file.

  python3 -IB gen_shards.py            write the shards into the repository
  python3 -IB gen_shards.py --verify   regenerate in memory and compare with the files there
  python3 -IB gen_shards.py --out DIR  write them elsewhere

Each entry of row.json (a centre interval with its box witnesses and its peak blocks in both
orientations) becomes one theorem `group<k> : gridCheck78 … = true := by decide +kernel`.
A shard holds consecutive entries and ends with `shard<s>`: every centre of its range lies in
one of its intervals.  The entries are cut into `--shards` runs of about equal work, measured
as (number of blocks) × (number of offsets), the size of gridCheck78's inner loop.

Before writing, every entry is replayed with emit_lean.grid_check78 and the centre intervals
are checked to be consecutive from 0 to 384, so a shard that would fail in Lean is not
written.
"""

import argparse
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import emit_lean  # noqa: E402

REPO = HERE.parents[2]
TARGET = REPO / "ErdosSwarm" / "Erdos530Gap78" / "GridData78"
CENTRES = 385  # centres 0, …, 384; the others follow by reflection (brief A3b-4)

STATEMENT = ("∃ first last ws left right,\n"
             "      first ≤ i ∧ i ≤ last ∧ gridCheck78 first last ws left right = true")


def work(group):
    first, last = group["centers"]
    offsets = min(119, first) + min(119, 768 - last) + 1
    return (len(group["left"]) + len(group["right"])) * offsets


def cut(groups, shards):
    """Indices [k0, k1) of `shards` consecutive runs of about equal work."""
    total = sum(work(g) for g in groups)
    bounds = [0]
    done = 0
    for k, g in enumerate(groups):
        done += work(g)
        while len(bounds) < shards and done * shards >= len(bounds) * total:
            bounds.append(k + 1)
    bounds.append(len(groups))
    runs = list(zip(bounds, bounds[1:]))
    if len(runs) != shards or any(a >= b for a, b in runs):
        raise SystemExit("cannot cut the certificate into that many shards")
    return runs


def shard_text(groups, k0, k1, s):
    lo, hi = groups[k0]["centers"][0], groups[k1 - 1]["centers"][1]
    blocks = sum(len(g["left"]) + len(g["right"]) for g in groups[k0:k1])
    out = [
        "import ErdosSwarm.Erdos530Gap78.GridCheck",
        "",
        f"/-! # Entries {k0}, …, {k1 - 1} (centres {lo}, …, {hi}) of the `R = 32` grid certificate",
        "for the 77/78 cover of Erdős #530 (brief A3b-3)",
        "",
        "Each entry of `experiments/erdos530/grid-certificate-78/row.json` is a centre interval",
        "`first … last` with its box witnesses `(H, L)` (111 heights in the 16-bit digits of `H`,",
        "level `L/6144000`) and, for the leftward and the rightward orientation, its blocks of peak",
        "distances `(end, witness index)`. `group<k>` is the kernel's evaluation of `gridCheck78`",
        f"(`GridCheck.lean`) on entry `k`; this file has {k1 - k0} entries with {blocks} blocks.",
        "Produced by `gen_shards.py` in that folder; do not edit. -/",
        "",
        "namespace ErdosSwarm.Erdos530Gap78.GridData78",
        "",
    ]
    for k in range(k0, k1):
        out.append(f"theorem group{k} : {emit_lean.lean_term(groups[k])} = true := by")
        out.append("  decide +kernel")
        out.append("")
    hyps = (f"(hi : i ≤ {hi})" if lo == 0 else f"(hlo : {lo} ≤ i) (hi : i ≤ {hi})")
    out.append(f"/-- Every centre from {lo} to {hi} lies in a centre interval that passes "
               "`gridCheck78`. -/")
    out.append(f"theorem shard{s} (i : ℕ) {hyps} :\n    {STATEMENT} := by")
    for k in range(k0, k1 - 1):
        last = groups[k]["centers"][1]
        out.append(f"  by_cases h{k} : i ≤ {last}")
        out.append(f"  · exact ⟨_, _, _, _, _, by omega, h{k}, group{k}⟩")
    out.append(f"  exact ⟨_, _, _, _, _, by omega, hi, group{k1 - 1}⟩")
    out.append("")
    out.append("end ErdosSwarm.Erdos530Gap78.GridData78")
    out.append("")
    return "\n".join(out)


def check(groups):
    expected = 0
    for k, group in enumerate(groups):
        first, last = group["centers"]
        if first != expected or last < first:
            raise SystemExit(f"entry {k}: centres {first}..{last} do not continue at {expected}")
        expected = last + 1
        ws = [(emit_lean.pack(w["boxes"]), w["level"]) for w in group["witnesses"]]
        if any(not 0 <= h < 65536 for w in group["witnesses"] for h in w["boxes"]):
            raise SystemExit(f"entry {k}: a height does not fit 16 bits")
        if any(len(w["boxes"]) != 111 for w in group["witnesses"]):
            raise SystemExit(f"entry {k}: a witness does not have 111 heights")
        ok, _ = emit_lean.grid_check78(first, last, ws, group["left"], group["right"])
        if not ok:
            raise SystemExit(f"entry {k}: the mirror of gridCheck78 fails")
    if expected != CENTRES:
        raise SystemExit(f"the intervals end at {expected - 1}, not at {CENTRES - 1}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certificate", type=Path, default=HERE / "row.json")
    parser.add_argument("--out", type=Path, default=TARGET)
    parser.add_argument("--shards", type=int, default=4)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    groups = json.loads(args.certificate.read_text(encoding="ascii"))
    check(groups)
    files = {}
    for s, (k0, k1) in enumerate(cut(groups, args.shards)):
        files[f"C{s:02d}.lean"] = shard_text(groups, k0, k1, s)
        lo, hi = groups[k0]["centers"][0], groups[k1 - 1]["centers"][1]
        print(f"C{s:02d}.lean: entries {k0}..{k1 - 1}, centres {lo}..{hi}, "
              f"work {sum(work(g) for g in groups[k0:k1])}, {len(files[f'C{s:02d}.lean'])} chars")
    if args.verify:
        present = sorted(p.name for p in args.out.glob("C*.lean"))
        if present != sorted(files):
            raise SystemExit(f"files differ: {present} in {args.out}")
        for name, text in files.items():
            if (args.out / name).read_text(encoding="utf-8") != text:
                raise SystemExit(f"{name} differs from the generator's output")
        print(f"{len(files)} shards in {args.out} equal the generator's output")
        return
    args.out.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        (args.out / name).write_text(text, encoding="utf-8")
    print(f"wrote {len(files)} shards to {args.out}")


if __name__ == "__main__":
    main()
