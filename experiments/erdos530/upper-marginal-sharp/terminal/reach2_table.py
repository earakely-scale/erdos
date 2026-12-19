"""Survival table for REACH2.md from reach2.log (or reach2_runs/*.log): one line per row of R, bottom to top, with
'core kept/9 · marks recorded/4' for each (L1, table) cell of the second reduction; '-' marks a job not yet run.
Then a fate table: per row and table (summed over L1 = 3..6), how the 36 core sites ended the second reduction
(U = kept, F = recorded, deleted by rule k with its reason) and the step range of the deletions, and which rule
recorded each mark.
Usage: python3 -B reach2_table.py [reach2.log]"""
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
JOB = re.compile(r"^job row=(\d+) L1=(\d) table=(\w+): ")
FATE = re.compile(r"^    (core|mark) r=\s*(\d+) site \d+: (.*)$")
SEC = re.compile(r"^  second reduction: .* queries=(\d+) .* \|C2\|=(\d+) core in C2=(\d)/9 marks recorded=(\d)/4$")


def cells(lines):
    out, key = {}, None
    for x in lines:
        m = JOB.match(x)
        if m:
            key = (int(m[1]), int(m[2]), m[3])
            continue
        s = SEC.match(x)
        if s and key:
            assert key not in out, key
            out[key] = tuple(map(int, s.groups()))
    return out


def fates(lines):
    """{(row, table): Counter of core outcomes}, {(row, table): [deletion steps]}, Counter of mark outcomes by table."""
    core, steps, marks, key = {}, {}, Counter(), None
    for x in lines:
        m = JOB.match(x)
        if m:
            key = (int(m[1]), m[3])
            core.setdefault(key, Counter())
            steps.setdefault(key, [])
            continue
        f = FATE.match(x)
        if not f:
            continue
        kind, what = f[1], f[3]
        d = re.match(r"deleted rule (\d) step (\d+): (queried, No|neighbour of recorded \d+)$", what)
        if kind == "mark":
            marks[key[1], "U" if what == "U" else re.sub(r" step \d+", "", what) if what.startswith("F") else
                  re.sub(r" step \d+: .*", "", what)] += 1
        elif d:
            core[key][f"rule {d[1]} " + ("No" if d[3] == "queried, No" else "nbr")] += 1
            steps[key].append(int(d[2]))
        else:
            assert what in ("U", "F") or what.startswith("F ("), what
            core[key][what.split()[0]] += 1
    return core, steps, marks


def main():
    if len(sys.argv) > 1:
        lines = Path(sys.argv[1]).read_text().splitlines()
    else:
        lines = [x for f in sorted(HERE.glob("reach2_runs/*_*_*.log")) for x in f.read_text().splitlines()]
    c = cells(lines)
    rows = sorted({k[0] for k in c})
    cols = [(L1, t) for L1 in (3, 4, 5, 6) for t in ("ordinary", "final")]
    print("| row | " + " | ".join(f"L1={L1} {t[:3]}" for L1, t in cols) + " |")
    print("|---:|" + "---:|" * len(cols))
    for r in rows:
        print(f"| {r} | " + " | ".join(f"{c[r, L1, t][2]} · {c[r, L1, t][3]}" if (r, L1, t) in c else "-"
                                       for L1, t in cols) + " |")
    print(f"cells: {len(c)}; core 9/9 with marks recorded: "
          f"{sum(1 for v in c.values() if v[2] == 9 and v[3] > 0)}; "
          f"marks 4/4 with core >= 4/9: {sum(1 for v in c.values() if v[3] == 4 and v[2] >= 4)}")
    core, steps, marks = fates(lines)
    kinds = sorted({k for v in core.values() for k in v})
    print()
    print("| row | table | " + " | ".join(kinds) + " | deletion steps |")
    print("|---:|---|" + "---:|" * len(kinds) + "---|")
    for (r, t) in sorted(core, key=lambda k: (k[0], k[1] != "ordinary")):
        st = steps[r, t]
        print(f"| {r} | {t} | " + " | ".join(str(core[r, t][k]) for k in kinds)
              + f" | {f'{min(st)}..{max(st)}' if st else '-'} |")
    print()
    print("marks (all rows and L1): " + "; ".join(f"{t} {k}: {n}" for (t, k), n in sorted(marks.items())))


if __name__ == "__main__":
    main()
