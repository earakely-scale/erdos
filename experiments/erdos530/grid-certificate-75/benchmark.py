"""Calibrate single-core exact replay against the accepted 77/78 and 102/103 grids."""

import argparse
import json
from pathlib import Path
from runpy import run_path
from statistics import median
from time import process_time

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "grid-certificate-78"


def timed(f, *args):
    start = process_time()
    f(*args)
    return process_time() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=5)
    args = parser.parse_args()
    if args.runs < 1:
        parser.error("runs must be positive")
    check = run_path(str(HERE / "verify.py"))
    cert = json.loads((HERE / "row.json").read_text())
    table = json.loads(check["TABLE"].read_text())
    check78 = run_path(str(OLD / "verify.py"))["replay"]
    rows78 = json.loads((OLD / "row.json").read_text())
    old = run_path(str(OLD / "benchmark.py"))
    rows103 = old["old_rows"]()
    new, prior, base = [], [], []
    for _ in range(args.runs):
        prior.append(timed(check78, rows78))
        new.append(timed(check["replay"], cert, table))
        base.append(timed(old["replay_103"], rows103))
    for name, times in [("74/75", new), ("77/78", prior), ("102/103", base)]:
        print(f"{name} Python CPU seconds " + ", ".join(f"{t:.4f}" for t in times))
    for label, seconds, times in [
            ("77/78 measured kernel", 64, prior),
            ("77/78 plan estimate", 7.208*60, prior),
            ("102/103 plan reference", 2400, base)]:
        typical = seconds*median(new)/median(times)/60
        slowest = seconds*max(new)/min(times)/60
        print(f"{label} gives {typical:.2f} kernel minutes by medians "
              f"({slowest:.2f} using slowest new / fastest reference)")


if __name__ == "__main__":
    main()
