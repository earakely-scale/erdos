"""Fit shared profiles, refine center blocks and serialize the accepted charge recipes."""

import argparse
import json
import sys
from itertools import groupby
from pathlib import Path

from rows import BOTH, CAPS, HERE, MERGE, RADIUS, STEP, find_row, grid

sys.path.insert(0, str(HERE.parent / "plan-94"))
from measure_grid import witness


def profiles():
    bulk, _, _ = witness(3720, 1860, 1860)
    merged = []
    for i in range(0, MERGE, STEP):
        row, _, _ = witness(i + 1860, i, i)
        merged.append(row[:i+RADIUS+1].tolist())
    return {"end": bulk[:RADIUS+1].tolist(),
            "center": bulk[1860-RADIUS:1860+RADIUS+1].tolist(), "merged": merged}


def generate():
    p = profiles()
    steps = find_row(p, 2*BOTH, BOTH, BOTH, (BOTH+BOTH//2, BOTH//2))
    if steps is None:
        raise ValueError("two-cut base failed")
    rays = []
    for a in range(BOTH):
        for b in CAPS:
            if b < a:
                continue
            count = find_row(p, a+b, a, a, (a+b//2,))
            if count is not None:
                rays.append([b, count])
                break
        else:
            raise ValueError(f"no right cut for arm {a}")
    boundary = []
    for a in range(1861):
        cuts = (a+930, a-930) if a == 1860 else (a+930,)
        count = find_row(p, a+1860, a, a, cuts)
        if count is None:
            raise ValueError(f"clipped right boundary failed for arm {a}")
        boundary.append(count)

    blocks = []
    for n in range(320, 3721, 4):
        # The exact clipped boundary is already certified with its required cuts.
        first = max(0, n-1859)

        def interior(a):
            return a < BOTH and n-a < rays[a][0]

        def visit(lo, hi):
            count = find_row(p, n, lo, hi)
            if count is not None:
                blocks.append([n, lo, hi, count])
                return
            if lo == hi:
                raise ValueError(f"singleton failed: n={n}, i={lo}")
            mid = (lo+hi)//2
            visit(lo, mid)
            visit(mid+1, hi)

        # Cover the short-cut interior first within each length, then certify
        # the complementary ranges directly, including all long-arm cases.
        groups = [(is_interior, list(group)) for is_interior, group in
                  groupby(range(first, n//2+1), key=interior)]
        for _, centers in sorted(groups, key=lambda part: not part[0]):
            for lo in range(centers[0], centers[-1]+1, 32):
                visit(lo, min(lo+31, centers[-1]))
    return {"profiles": p, "both": steps, "rays": rays, "boundary": boundary, "blocks": blocks}


def serialize(data):
    """Keep every decoded [n, lo, hi, steps] record on a separately searchable line."""
    def compact(value):
        return json.dumps(value, separators=(",", ":"))

    def rows(values, per_line):
        return ",\n".join("  " + ",".join(compact(v) for v in values[i:i+per_line])
                          for i in range(0, len(values), per_line))

    p = data["profiles"]
    lines = [
        "{", '"profiles":{', '"end":' + compact(p["end"]) + ",",
        '"center":' + compact(p["center"]) + ",", '"merged":[',
        rows(p["merged"], 1), "]},", '"both":' + compact(data["both"]) + ",",
        '"rays":[', rows(data["rays"], 16), "],",
        '"boundary":[', rows(data["boundary"], 64), "],",
        '"blocks":[', rows(data["blocks"], 1), "]", "}",
    ]
    return "\n".join(lines) + "\n"


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--output", type=Path, default=HERE/"rows.json")
    args = cli.parse_args()
    data = generate()
    raw = serialize(data)
    args.output.write_text(raw)
    print(f'{len(data["blocks"]):,} direct blocks, {len(data["boundary"]):,} clipped boundaries, '
          f'{len(data["rays"]):,} shorter single cuts, one shorter double cut')
    print(f'{len(raw):,} certificate bytes')


if __name__ == "__main__":
    main()
