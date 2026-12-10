"""Emit the G1c replay modules ErdosSwarm/Erdos530Gap94/GridReplay/*.lean from rows.json.

Only the 40,690 records that `BaseRows` needs are emitted: the 1,861 boundary singletons
(module B, record a is the block at (a + 1860, a)) and the 38,829 direct blocks sorted by
length and lower center (modules D00, D01, ..., 2,048 records each). Every module replays its
records against `GridCheck.replay` in theorems of 128 records (`decide +kernel`), and the
direct modules also run the coverage chain `GridCover.scan`.

    python3 -B experiments/erdos530/grid-certificate-94/emit_replay.py
"""

import argparse
import json
from pathlib import Path

from benchmark import packed

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PER_MODULE = 2048
PER_THEOREM = 128
NS = "ErdosSwarm.Erdos530Gap94"


def code_of(n, lo, hi, steps, mode):
    if not (0 <= n < 4096 and 0 <= lo < 2048 and 0 <= hi - lo < 32 and 0 <= steps < 64
            and 0 <= mode <= 2):
        raise ValueError(f"not a 36-bit record: {(n, lo, hi, steps, mode)}")
    return n | (lo << 12) | ((hi - lo) << 23) | (steps << 28) | (mode << 34)


def pack_codes(codes):
    value = 0
    for k, c in enumerate(codes):
        value |= c << (36 * k)
    return value


def advance(st, code):
    """Python mirror of GridCover.advance."""
    n, nxt = st
    m, lo, w = code & 4095, (code >> 12) & 2047, (code >> 23) & 31
    if m == n and lo == nxt:
        return (n, lo + w + 1)
    if n // 2 < nxt and m == n + 4 and lo == max(0, n + 4 - 1859):
        return (n + 4, lo + w + 1)
    raise ValueError(f"chain breaks at state {st} with record {(m, lo, lo + w)}")


def tables_module(profiles):
    d = [abs(x - 185) for x in range(371)]
    k = [5 * 186**2 * (x == 0) + 11 * max(0, 186 - x) for x in d]
    b = [min(79, max(0, 186 - x)) for x in d]
    pulse = [min(82, 84 - x)**2 for x in range(84)]
    shapes = [k, b, [x * x for x in b], pulse, pulse[::-1],
              [x * x for x in pulse], [x * x for x in pulse[::-1]]]
    ends = profiles["end"]
    lines = [
        f"import {NS}.GridSound",
        "",
        "/-!",
        "# Tables and profiles of the G1a certificate (brief G1c, Erdős #530)",
        "",
        "Printed by `experiments/erdos530/grid-certificate-94/emit_replay.py`; do not edit.",
        "The seven kernel, transfer and pulse tables and the 14 stored charge profiles of",
        "`rows.json`, as `benchmark.py` packs them. `shapesOK` checks the tables against",
        "`GridSound.ShapesOK`.",
        "-/",
        "",
        f"namespace {NS}.GridReplay",
        "",
        f"open {NS}.GridCheck {NS}.GridSound",
        "",
        "def shapes : Shapes := ⟨" + ",\n  ".join(map(packed, shapes)) + "⟩",
        "",
        "def mergedProfile : ℕ → ℕ",
    ]
    for i, values in enumerate(profiles["merged"]):
        lines.append(f"  | {i} => {packed(values)}")
    lines.append("  | _ => 0")
    lines.append("")
    lines.append("def profiles : Profiles := ⟨" + ",\n  ".join(
        map(packed, [ends, ends[::-1], profiles["center"]])) + ",\n  mergedProfile⟩")
    lines.append("")
    lines.append("theorem shapesOK : ShapesOK shapes :=")
    lines.append("  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,")
    lines.append("    by decide +kernel, by decide +kernel, by decide +kernel⟩")
    lines.append("")
    lines.append(f"end {NS}.GridReplay")
    return "\n".join(lines) + "\n"


def data_module(name, doc, codes, extra):
    count = len(codes)
    slices = (count + PER_THEOREM - 1) // PER_THEOREM
    lines = [
        f"import {NS}.GridReplay.Tables",
        f"import {NS}.GridCover",
        "",
        "/-!",
        f"# G1c replay module {name} (Erdős #530, 0.94 plan)",
        "",
        "Printed by `experiments/erdos530/grid-certificate-94/emit_replay.py`; do not edit.",
        doc,
        "Each `rT` replays records `128 T` through `128 T + 127` by kernel evaluation.",
        "-/",
        "",
        f"namespace {NS}.GridReplay.{name}",
        "",
        f"open {NS}.GridCheck {NS}.GridCover {NS}.GridReplay",
        "",
        f"def count : ℕ := {count}",
        "",
        f"def codes : ℕ := {hex(pack_codes(codes))}",
        "",
        "set_option maxRecDepth 64000",
        "set_option maxHeartbeats 80000000",
        "-- Elaborating the replay theorems one at a time keeps peak memory near 4.5 GB per module;",
        "-- with asynchronous elaboration the kernel work of all slices stays live (25 GB for D18).",
        "set_option Elab.async false",
        "",
    ]
    for t in range(slices):
        lines.append(f"theorem r{t} : replay shapes profiles (min 128 (count - 128 * {t})) "
                     f"(slice codes {t}) = true := by decide +kernel")
        lines.append("")
    names = ", ".join(f"r{t}" for t in range(slices))
    lines += [
        "theorem good : ∀ k < count, Good shapes profiles (rec codes k) :=",
        f"  good_of_slices {slices} (by decide) fun t ht => by",
        "    interval_cases t",
        f"    exacts [{names}]",
        "",
    ]
    lines += extra
    lines.append(f"end {NS}.GridReplay.{name}")
    return "\n".join(lines) + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=HERE / "rows.json")
    cli.add_argument("--out", type=Path, default=ROOT / "ErdosSwarm/Erdos530Gap94/GridReplay")
    args = cli.parse_args()
    data = json.loads(args.data.read_text())
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "Tables.lean").write_text(tables_module(data["profiles"]))

    bnd = [code_of(a + 1860, a, a, steps, 2 if a == 1860 else 1)
           for a, steps in enumerate(data["boundary"])]
    assert len(bnd) == 1861
    (args.out / "B.lean").write_text(data_module(
        "B", "Record `a` is the boundary singleton at `(a + 1860, a)` (`bndOK`).", bnd,
        ["theorem bnd : bndOK codes = true := by decide +kernel", ""]))

    blocks = sorted(tuple(b) for b in data["blocks"])
    direct = [code_of(n, lo, hi, steps, 0) for n, lo, hi, steps in blocks]
    modules = []
    st = (320, 0)
    for j in range(0, len(direct), PER_MODULE):
        part = direct[j:j + PER_MODULE]
        start = st
        for c in part:
            st = advance(st, c)
        name = f"D{j // PER_MODULE:02d}"
        modules.append((name, start, st))
        doc = (f"Direct blocks {j} through {j + len(part) - 1} in the order of (length, center): "
               f"the scan runs from state {start} to {st}.")
        (args.out / f"{name}.lean").write_text(data_module(
            name, doc, part,
            [f"theorem chain : scan count codes {start} = some {st} := by decide +kernel", ""]))
    assert st == (3716, 1859), st
    print(f"{len(bnd)} boundary and {len(direct)} direct records in {len(modules)} direct modules")
    for name, start, end in modules:
        print(name, start, end)


if __name__ == "__main__":
    main()
