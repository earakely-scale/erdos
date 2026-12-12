"""Generate or verify the odd capped-arm endpoints for the 0.9295 row.

    python3 -B odd_capped.py generate /tmp/odd-capped-ends.txt
    python3 -B odd_capped.py verify odd-capped-ends.txt

Line b (starting at zero) gives the inclusive shift-index endpoints shared by
the sixteen odd left arms from 32*b+1 through 32*b+31. Each has right arm 768.
Bisection accepts an interval once every arm in the block passes its cost check.
Verification recomputes every cost from the individual physical shifts.
"""

import argparse
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "plan-93"))
import batch
import batch_verify
import combined
import combined_replay
import sample


def block_ends(first_arm):
    arms = range(first_arm, first_arm + 32, 2)
    last = sample.nshifts(first_arm + 768) - 1

    def passes(lo, hi):
        return all(
            batch.interval_cost(a + 768, a, lo, hi, batch.cuts_for(a, 768))
            <= combined.limit(a + 768)
            for a in arms
        )

    lo = 0
    while lo <= last:
        if not passes(lo, lo):
            raise ValueError(f"singleton shift index {lo} fails in block starting at {first_arm}")
        good, bad = lo, last + 1
        while bad - good > 1:
            mid = (good + bad) // 2
            if passes(lo, mid):
                good = mid
            else:
                bad = mid
        yield good
        lo = good + 1


def generate(path):
    rows = [list(block_ends(a)) for a in range(1, 769, 32)]
    path.write_text("".join(",".join(map(str, ends)) + "\n" for ends in rows))
    print(f"{len(rows)} blocks, {sum(map(len, rows))} stored endpoints")


def verify(path):
    # Enumerate the physical lengths, independently of the search over arm blocks.
    rows = [list(map(int, line.split(","))) for line in path.read_text().splitlines()]
    assert len(rows) == 24
    centers = {(n, n - 768) for n in range(768, 1537) if n % 2}
    expected = batch_verify.expected_centers(set(), centers)
    records = []
    for (n, a), cuts in sorted(expected.items()):
        assert cuts == (a + 384,)
        assert combined.limit(n) == (10000*n - 240*2721) * 287 * 65536**2 // 10000
        lo = 0
        for hi in rows[a // 32]:
            records.append(combined.Record(n, a, lo, hi, cuts))
            lo = hi + 1

    # For every record reconstruct all physical shifts, compare the full local
    # row with the clipped lookup, and run a separate Python-integer decoder.
    weights = combined_replay.scalar_kernel()
    assert weights == combined.WEIGHTS.tolist()
    report, count, scalar_count = batch_verify.verify(records, expected, 1, weights)
    worst = min(report, key=lambda row: row[3])
    print(f"{len(report)} odd capped centers, {sum(row[4] for row in report)} physical shifts")
    print(f"{count} records, {scalar_count} independent scalar cost checks")
    print(f"minimum integer slack {worst[3]} at length {worst[0]}, left arm {worst[1]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("generate", "verify"))
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    combined.C.BETA = Fraction(2721, 10000)
    combined.check_bounds()
    if args.command == "generate":
        generate(args.path)
    else:
        verify(args.path)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
