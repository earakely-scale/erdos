#!/usr/bin/env python3
"""DENSITY4_HDIST_K8, step 1 (Erdős #530, BOUND part P6κ): choose the k = 8 layouts.

Same rule as DENSITY4_SEEDS (density4_seeds.row, first half): for layout seed 1..5 at L = 6,
table 'ordinary', k = 8, scan h over density4_random.HH_GRID and P over density4_seeds.grid(T)
(factor sqrt 2 per step) in order; classify each candidate with density4_seeds.classify
(imported unchanged); the first `pass` is chosen. density4_seeds.verify (the multi-order replay)
is NOT run here (cost); the chosen line has the same format as density4_seeds.log's.
Seeds run in parallel (multiprocessing, one worker per seed); output is printed in seed order, so the
log is deterministic. Per-seed times go to stderr.

Budget split (measured-cost fallback of the task): seeds 1, 2 pass at j = 8 (9 candidates each) and
fit the 20-min replay budget; seeds 3, 4, 5 need 11-12 candidates (about 23 min for the slowest
seed alone) and are chosen by a separate, opt-in run whose log is committed beside it:

  python3 -IB density4_hdist_k8_choose.py       > density4_hdist_k8_choose.log       # seeds 1 2 (default)
  python3 -IB density4_hdist_k8_choose.py 3 4 5 > density4_hdist_k8_choose_s345.log # outside budget
"""
import io
import sys
import time
from multiprocessing import Pool
from pathlib import Path

if not __debug__:
    sys.exit("run without -O: the checks are assertions")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
_argv, sys.argv = sys.argv, sys.argv[:1]
import density4_seeds as ds  # noqa: E402
from density4_random import HH_GRID  # noqa: E402
from reach_fastrefine import thresholds  # noqa: E402
sys.argv = _argv

SEEDS = [int(a) for a in sys.argv[1:]] or [1, 2]
ROWS = [(6, 8, s) for s in SEEDS]


def row(args):
    level, k, seed = args
    t0 = time.time()
    out = io.StringIO()
    T = thresholds(level, "ordinary")[3]
    G = ds.grid(T)
    print(f"seeds L={level} table=ordinary k={k} layout_seed={seed}", file=out)
    chosen = None
    for hh in HH_GRID:
        if hh >= T // 2 or chosen:
            break
        for j, P in enumerate(G):
            c, data = ds.classify(level, "ordinary", k, hh, P, seed)
            print(f"  hh={hh} j={j} P={P}: {c}", file=out)
            if c == "pass":
                chosen = (hh, j, P, data)
                break
    if not chosen:
        print("  RESULT no layout on the grid", file=out)
    else:
        hh, j, P, (H, ref, mx) = chosen
        print(f"  chosen: hh={hh} j={j} P={P} S={H['S']} R={H['R']} |U|={len(H['host'])} "
              f"initial_quads={len(ref.quads)}", file=out)
    return out.getvalue(), time.time() - t0


def main():
    with Pool(len(ROWS)) as pool:
        for (L, k, s), (txt, dt) in zip(ROWS, pool.map(row, ROWS)):
            sys.stdout.write(txt)
            print(f"row L={L} k={k} seed={s}: {dt:.0f} s", file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
