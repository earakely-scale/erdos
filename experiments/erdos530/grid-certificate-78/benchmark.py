"""Time the two integer replays on one core, using the accepted 102/103 data for calibration."""

import argparse
import json
import re
from pathlib import Path
from runpy import run_path
from statistics import median
from time import process_time


HERE = Path(__file__).resolve().parent
OLD_DATA = HERE.parents[2] / "ErdosSwarm" / "Erdos530Gap103" / "GridData"
FIELD = 2**96
MASK = FIELD - 1


def old_rows():
    pattern = r"gridCheck (\d+) (\d+) (\d+) \(expand (0x[0-9a-f]+)\)"
    rows = [(int(i), int(level), int(overlap), int(charge, 16))
            for path in sorted(OLD_DATA.glob("C*.lean"))
            for i, level, overlap, charge in re.findall(pattern, path.read_text(encoding="utf8"))]
    if [r[0] for r in rows] != list(range(385)):
        raise ValueError("expected all 385 accepted 102/103 cells")
    return rows


def pack(digits):
    value = 0
    for digit in reversed(digits):
        value = (value << 96) + digit
    return value


def ones(n):
    return ((1 << (96 * n)) - 1) // MASK


def old_node(n):
    heights = (1000, 825, 665, 515, 390, 275, 175, 85, 5, 0)
    i, r = divmod(n, 12)
    return (12 - r) * heights[i] + r * heights[i + 1] if i < 9 else 0


def replay_103(rows):
    """Expand the actual hex fields and evaluate every test of GridCheck.lean."""
    kernel = 17 * ones(168)**2 + (225792 << (96 * 167))
    envelope = [old_node(max(k - 2, 0)) for k in range(110)]
    left, right = pack(envelope), pack(envelope[::-1])
    o769, o879, o1104 = (ones(n) for n in (769, 879, 1104))
    g, h = o1104 << 95, o879 << 95
    for i, level, overlap, compact in rows:
        a = pack([(compact >> (16 * k)) & 65535 for k in range(769)])
        product = a * kernel
        centered = kernel << (96 * i)
        threshold = (level * o769) << (96 * 167)
        weighted = pack([((a >> (96 * k)) & MASK) * min(7644, 170 * max(0, 169 - max(abs(k - i), 1)))
                         for k in range(769)])
        y = product >> (96 * 167)
        energy = sum(((y >> (96 * k)) & MASK) * ((a >> (96 * k)) & MASK) for k in range(769))
        ok = (a < 1 << (96 * 769) and a & ((FIELD - 2**16) * o769) == 0
              and max(level, overlap) < 2**95
              and max(0, product + 4991488 * centered + g - threshold) & g == g
              and max(0, product + 2495744 * centered + 1907746713 * o1104 + g - threshold) & g == g
              and max(0, overlap * o879 + h - weighted * left) & h == h
              and max(0, overlap * o879 + h - weighted * right) & h == h
              and 37438679161447224622276 + 140625 * energy + 5849400 * overlap
              < 4463998560000 * level + 223183472530636800 * old_node(i))
        if not ok:
            raise ValueError(f"accepted 102/103 check failed at center {i}")


def timed(f, data):
    start = process_time()
    f(data)
    return process_time() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=5)
    parser.add_argument("--reference-seconds", type=float, default=2400,
                        help="single-core kernel time for the old row (PLAN.md uses 2400)")
    args = parser.parse_args()
    if args.runs <= 0 or args.reference_seconds <= 0:
        parser.error("runs and reference seconds must be positive")
    rows = old_rows()
    groups = json.loads((HERE / "row.json").read_text(encoding="ascii"))
    replay_78 = run_path(str(HERE / "verify.py"))["replay"]
    old, new = [], []
    for _ in range(args.runs):
        old.append(timed(replay_103, rows))
        new.append(timed(replay_78, groups))

    def times(values):
        return ", ".join(f"{v:.6f}" for v in values)

    print(f"Python CPU seconds, 102/103: {times(old)}")
    print(f"Python CPU seconds, 77/78:   {times(new)}")
    reference = args.reference_seconds
    print(f"reference kernel seconds {reference:.2f}")
    typical = median(new) / median(old)
    slowest = max(new) / min(old)
    print(f"median ratio {typical:.6f}, estimate {reference * typical / 60:.3f} minutes")
    print(f"slowest new / fastest old ratio {slowest:.6f}, estimate {reference * slowest / 60:.3f} minutes")


if __name__ == "__main__":
    main()
