"""Generate replayable edge-shift interval records for whole lengths (G1c′).

Usage: python3 -B batch.py OUTPUT.txt [--length N ...] [--center N:I ...] [--summary FILE.tsv]

For each selected length the generator enumerates every center that `EdgeRows`
(Data.lean) asks for: n = a + b and i = a with a ≤ b ≤ 768, 288 ≤ n, and 8 | n or b = 768.
The cuts come from the two Shoulder clauses: i + 384 when b = 768, then i - 384 when
a = 768. `--center N:I` adds one center, which must also satisfy these conditions.

For every center the records partition the shift-list indices 0 .. nshifts(n)-1 into
inclusive intervals. Each interval passes combined.fast_cost, the combined decoder's
integer cost with the five final tents, against combined.limit(n). Starting at the
first uncovered index, a binary search chooses the right endpoint. It assumes nothing:
every chosen interval was evaluated and passed, so the cover is valid even where the
cost is not monotone in the interval. It is not always the longest passing interval.

The output uses the n:i:lo:hi[:cut,...] format of combined-specs.txt, ordered by n,
then i, then lo. Check it with batch_verify.py.
"""

import argparse
import hashlib
import time
from pathlib import Path

import combined
import sample as ref
import sample_lookup as lookup

MAX_ARM = 768
MIN_LENGTH = 288


def cuts_for(a, b):
    """The cut positions the Shoulder clauses of EdgeRows require for arms a ≤ b."""
    cuts = []
    if b == MAX_ARM:
        cuts.append(a + MAX_ARM // 2)
    if a == MAX_ARM:
        cuts.append(a - MAX_ARM // 2)
    return tuple(cuts)


def admissible(n, i):
    a, b = i, n - i
    return 0 <= a <= b <= MAX_ARM and n >= MIN_LENGTH and (n % 8 == 0 or b == MAX_ARM)


def centers(n):
    """Every admissible (i, cuts) at length n, in increasing i."""
    return [(i, cuts_for(i, n - i)) for i in range(n // 2 + 1) if admissible(n, i)]


def interval_cost(n, i, lo, hi, cuts):
    segs = lookup.segments(n, lo, hi)
    row = lookup.assemble_py(n, i, segs)
    return combined.fast_cost(n, i, row, cuts)


def cover(n, i, cuts):
    """Yield (record, cost) pairs that partition the edge-shift indices of one center."""
    last = ref.nshifts(n) - 1
    bound = combined.limit(n)
    lo = 0
    evaluations = 0
    while lo <= last:
        good_cost = interval_cost(n, i, lo, lo, cuts)
        evaluations += 1
        if good_cost > bound:
            raise ValueError(f"single index {lo} fails for {(n, i, cuts)}")
        good, bad = lo, last + 1
        while bad - good > 1:
            mid = (good + bad) // 2
            cost = interval_cost(n, i, lo, mid, cuts)
            evaluations += 1
            if cost <= bound:
                good, good_cost = mid, cost
            else:
                bad = mid
        yield combined.Record(n, i, lo, good, cuts), good_cost, evaluations
        evaluations = 0
        lo = good + 1


def parse_center(text):
    n, i = map(int, text.split(":"))
    if not admissible(n, i):
        raise argparse.ArgumentTypeError(f"{text} is not an EdgeRows center")
    return n, i


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("output", type=Path)
    parser.add_argument("--length", type=int, action="append", default=[])
    parser.add_argument("--center", type=parse_center, action="append", default=[])
    parser.add_argument("--summary", type=Path, help="per-center TSV of counts and slacks")
    args = parser.parse_args()
    combined.check_bounds()
    jobs = {(n, i): cuts for n in args.length for i, cuts in centers(n)}
    for n, i in args.center:
        jobs[(n, i)] = cuts_for(i, n - i)
    if not jobs:
        parser.error("select at least one --length or --center")
    specs, rows = [], ["n\ti\tcuts\tshifts\trecords\tsplit\tevaluations\tmin_slack\tseconds"]
    by_length = {}
    for (n, i), cuts in sorted(jobs.items()):
        start = time.perf_counter()
        found = list(cover(n, i, cuts))
        seconds = time.perf_counter() - start
        slack = min(combined.limit(n) - cost for _, cost, _ in found)
        evals = sum(e for _, _, e in found)
        split = sum(len(r.segments()) == 2 for r, _, _ in found)
        specs.extend(r.spec() for r, _, _ in found)
        rows.append(f"{n}\t{i}\t{','.join(map(str, cuts))}\t{ref.nshifts(n)}\t{len(found)}"
                    f"\t{split}\t{evals}\t{slack}\t{seconds:.2f}")
        tally = by_length.setdefault(n, [0, 0, 0, None, 0.0])
        tally[0] += 1
        tally[1] += len(found)
        tally[2] += evals
        tally[3] = slack if tally[3] is None else min(tally[3], slack)
        tally[4] += seconds
    text = "\n".join(specs) + "\n"
    args.output.write_text(text)
    if args.summary:
        args.summary.write_text("\n".join(rows) + "\n")
    for n, (count, records, evals, slack, seconds) in sorted(by_length.items()):
        print(f"n={n} centers={count} records={records} evaluations={evals} "
              f"min_slack={slack} seconds={seconds:.1f}")
    digest = hashlib.sha256(text.encode()).hexdigest()
    print(f"{len(specs)} records written to {args.output}; sha256 {digest}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
