"""Generate, verify or tabulate the Erdős #530 finite-host experiment."""
import argparse
from collections import defaultdict
import json
from math import sqrt
import sys
from tempfile import TemporaryDirectory

from certificates import (
    HERE, bits, check_witness, compile_tools, exact, members, upper_bound, verify_upper,
)
from hosts import BOXES, constructive, survey, swap_bank
from near import TARGETS, near_rows, verify_census

# Additional intervals used to calibrate the bounds between ruler jumps.
INTERVAL_ONLY = {150, 152, 160, 178, 180, 184, 198, 200, 204, 208, 217, 220,
                 224, 240, 246, 247, 256, 270, 280, 284, 285, 288}
SIZES = sorted(BOXES.keys() | TARGETS.keys() | INTERVAL_ONLY)
DATA = HERE / "results.jsonl"


def generate(n, binaries):
    if n in BOXES:
        for family, label, host, axes, search in survey(n, binaries):
            assert len(host) == n and host == sorted(set(host))
            if n <= 56:
                method = "cyclic" if n <= 36 else "integer"
                witness, upper, proof = exact(host, method, binaries)
            else:
                initial = []
                if search:
                    mask = bits(host)
                    patterns = swap_bank(n, search["ambient"])
                    initial = list(members(max((p & mask for p in patterns), key=int.bit_count)))
                witness = constructive(host, initial)
                upper, proof = upper_bound(host, len(witness), axes)
            row = {"n": n, "family": family, "id": label, "host": host,
                   "witness": witness, "upper": upper, "proof": proof}
            if search:
                row["search"] = search
            yield row
    if n in TARGETS:
        yield from near_rows(n, binaries)
    if n in INTERVAL_ONLY:
        host = list(range(n))
        witness = constructive(host)
        upper, proof = upper_bound(host, len(witness))
        yield {"n": n, "family": "interval", "id": "interval", "host": host,
               "witness": witness, "upper": upper, "proof": proof}


def load_rows(selected):
    rows = [json.loads(line) for line in DATA.read_text().splitlines()]
    return [row for row in rows if row["n"] in selected]


def verify(rows, selected, binaries, cross):
    interval_caps = {r["n"]: r["upper"] for r in rows if r["id"] == "interval"}
    expected = {}
    for n in selected:
        if n in BOXES:
            for family, name, host, _, search in survey(n, binaries):
                expected[n, name] = (family, host, search)
                if search and search["method"] == "templates":
                    ambient = range(search["ambient"])
                    for p in swap_bank(n, len(ambient)):
                        check_witness(ambient, list(members(p)))
        if n in INTERVAL_ONLY:
            expected[n, "interval"] = ("interval", list(range(n)), None)
        if n in TARGETS:
            for row in near_rows(n, binaries):
                expected[n, row["id"]] = row
    assert len(rows) == len(expected)
    for row in rows:
        n, name, host = row["n"], row["id"], row["host"]
        reference = expected.pop((n, name))
        if isinstance(reference, dict):
            assert row == reference
        else:
            assert (row["family"], host, row.get("search")) == reference
        assert len(host) == n and host == sorted(set(host))
        check_witness(host, row["witness"])
        assert len(row["witness"]) <= row["upper"] <= n
        verify_upper(row, binaries)
        if "window" in row:
            verify_census(row)
        assert interval_caps[n] - len(row["witness"]) <= 1
        if search := row.get("search"):
            for trial in search["trials"]:
                lower = len(trial[2]) if search["method"] == "exact" else trial[2]
                assert interval_caps[n] - lower <= 1
        positive_census = "window" in row and bool(row["window"][-1]["exceptional"])
        if row["proof"]["method"] == "cyclic" or (cross and positive_census):
            # The suffix search uses integer differences and a different branching order.
            _, size, proof = exact(host, "integer", binaries)
            assert size == row["upper"]
            if positive_census:
                print(f"N={n} independent integer maximum {size}, {proof['nodes']} nodes")
    assert not expected


def family_tables(rows):
    sizes = sorted({r["n"] for r in rows})
    groups = defaultdict(list)
    for row in rows:
        groups[row["family"], row["n"]].append(row)
    families = list(dict.fromkeys(r["family"] for r in rows))
    labels = {"interval": "Interval", "box2": "2D box", "box3": "3D box",
              "AP union": "Union of progressions", "swaps": "Swap search",
              "targeted holes": "Targeted holes"}
    labels.update({f"delete {p}%": f"Random, {p}% deletion" for p in (1, 10, 25, 50)})
    for ratio in (False, True):
        print("| Family | " + " | ".join(map(str, sizes)) + " |")
        print("|---" * (len(sizes) + 1) + "|")
        for family in families + ["All surveyed"]:
            cells = []
            for n in sizes:
                group = ([r for r in rows if r["n"] == n] if family == "All surveyed"
                         else groups[family, n])
                if not group:
                    cells.append("—")
                    continue
                lo = min(len(r["witness"]) for r in group)
                hi = min(r["upper"] for r in group)
                def fmt(v):
                    return f"{v/sqrt(n):.3f}" if ratio else str(v)
                cells.append(fmt(lo) if lo == hi else f"{fmt(lo)}–{fmt(hi)}")
            print(f"| {labels.get(family, family)} | " + " | ".join(cells) + " |")
        print()


def table(rows):
    highlighted = set(BOXES) | {r["n"] for r in rows
                                if r.get("window") and r["window"][-1]["exceptional"]}
    primary = [r for r in rows if r["n"] in highlighted]
    if primary:
        family_tables(primary)
    census_rows = [r for r in rows if "window" in r]
    if census_rows:
        print("| N | Interval | Holes | Ruler placements | Exceptional hosts / hosts | Minimum |")
        print("|---|---|---|---|---|---|")
        for r in census_rows:
            c = r["window"][-1]
            print(f"| {r['n']} | {r['proof']['marks']} | {c['holes']} | {c['placements']} | "
                  f"{len(c['exceptional']):,} / {c['hosts']:,} | {r['upper']} |")
        print()
    brackets = defaultdict(list)
    for r in rows:
        if r["n"] in INTERVAL_ONLY:
            brackets[len(r["witness"]), r["upper"]].append(str(r["n"]))
    if brackets:
        print("| Interval maximum | Additional sizes N |")
        print("|---|---|")
        for (lo, hi), values in sorted(brackets.items()):
            print(f"| {lo if lo == hi else f'{lo}–{hi}'} | {', '.join(values)} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["generate", "verify", "table"])
    parser.add_argument("--size", type=int, nargs="+", choices=SIZES, default=SIZES)
    parser.add_argument("--cross", action="store_true",
                        help="also solve the three interval-beating hosts by integer suffix search")
    args = parser.parse_args()
    if args.cross and args.action != "verify":
        parser.error("--cross applies to verify")
    selected = sorted(set(args.size))
    if args.action == "table":
        table(load_rows(selected))
        return
    with TemporaryDirectory() as tmp:
        binaries = compile_tools(tmp)
        if args.action == "generate":
            for n in selected:
                for row in generate(n, binaries):
                    check_witness(row["host"], row["witness"])
                    assert len(row["witness"]) <= row["upper"]
                    print(json.dumps(row, separators=(",", ":")), flush=True)
                print(f"completed N={n}", file=sys.stderr, flush=True)
        else:
            rows = load_rows(selected)
            verify(rows, selected, binaries, args.cross)
            tight = sum(len(r["witness"]) == r["upper"] for r in rows)
            censuses = sum("window" in row for row in rows)
            print(f"Verification passed (hosts {len(rows)}, exact maxima {tight}, "
                  f"deletion censuses {censuses}).")


if __name__ == "__main__":
    main()
