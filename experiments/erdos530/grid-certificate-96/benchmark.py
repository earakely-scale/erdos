"""Kernel-time estimate for the W5c certificate, calibrated as in grid-certificate-78.

Times, on one core in process CPU time, five interleaved runs of
  (old) the integer replay of the 385 accepted 102/103 cells (replay_103 from
        ../grid-certificate-78/benchmark.py, data from ErdosSwarm/Erdos530Gap103/GridData),
  (new) the integer replay of every finite check of verify.py,
and scales by the two references of grid-certificate-78: the plan's 2,400 kernel-seconds
for the 102/103 cells, and the local `lake env lean -j1` calibration of 193.52 s
(grid-certificate-78/run.log).  These are estimates for the arithmetic of a future
checker, which is assumed to do one pass per case as verify.py does.

Run from this directory: python3 -B benchmark.py
"""

import json
from pathlib import Path
from runpy import run_path
from statistics import median
from time import process_time

import verify

HERE = Path(__file__).resolve().parent
OLD = run_path(str(HERE.parent / "grid-certificate-78" / "benchmark.py"))


def replay_new(row):
    for a, b, _kind, builder in verify.cases(row):
        H = verify.build(row, builder, a, b)
        lhs, rhs = verify.lhs_rhs(H, a + b, a, row["C"])
        assert lhs <= rhs


def timed(f, data):
    t = process_time()
    f(data)
    return process_time() - t


def main():
    with open(HERE / "row.json") as f:
        row = json.load(f)
    old_rows = OLD["old_rows"]()
    olds, news = [], []
    for _ in range(5):
        olds.append(timed(OLD["replay_103"], old_rows))
        news.append(timed(replay_new, row))
    ratio = median(news) / median(olds)
    worst = max(news) / min(olds)
    print("old 102/103 replay CPU s:", " ".join(f"{t:.3f}" for t in olds))
    print("new W5c replay CPU s:    ", " ".join(f"{t:.3f}" for t in news))
    for name, ref in (("plan reference 2400 s", 2400.0), ("local lean calibration 193.52 s", 193.52)):
        print(f"{name}: median ratio {ratio:.4f} -> {ratio * ref / 60:.2f} kernel-minutes; "
              f"slowest new / fastest old {worst:.4f} -> {worst * ref / 60:.2f} kernel-minutes")


if __name__ == "__main__":
    main()
