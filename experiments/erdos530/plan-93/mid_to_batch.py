"""Expand mid-ends.txt lines n:i:e1,...,ek into batch records n:i:lo:hi[:cut] for batch_verify.py.

Usage: python3 -B mid_to_batch.py mid-ends.txt OUT.txt [--length n ...]
The edge-shift indices of a center run from 0 to 654 (655 shifts when n >= 655).  The capped
center i = n - 768 of a length n >= 768 gets the shoulder cut i + 384 on every record.
"""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("ends", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--length", type=int, action="append", default=[])
    args = parser.parse_args()
    keep = set(args.length)
    lines = []
    for line in args.ends.read_text().splitlines():
        n, i, ends = line.split(":")
        n, i = int(n), int(i)
        if keep and n not in keep:
            continue
        cut = f":{i + 384}" if n - i == 768 else ""
        lo = 0
        for e in map(int, ends.split(",")):
            lines.append(f"{n}:{i}:{lo}:{e}{cut}")
            lo = e + 1
    args.out.write_text("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
