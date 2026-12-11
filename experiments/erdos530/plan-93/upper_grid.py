"""Generate the shared upper-grid endpoints or expand them to batch_verify.py records."""

import argparse
from pathlib import Path

import batch

FIRST = 1024
LAST = 1536
LENGTHS = range(FIRST, LAST + 1, 8)
# Probe the small-arm boundary, the center of the first length, and longer lengths.
PROBES = ((1024, 256), (1024, 310), (1024, 512), (1048, 280),
          (1104, 336), (1280, 512), (1440, 672), (1536, 768))
HEADROOM = 25_000_000_000


def find_endpoints():
    """Greedily find a single partition at the probe centers. Replay checks all centers."""
    lo = 0
    last = batch.ref.nshifts(FIRST) - 1
    while lo <= last:
        def passes(hi):
            return all(batch.interval_cost(n, i, lo, hi, batch.cuts_for(i, n - i))
                       <= batch.combined.limit(n) - HEADROOM for n, i in PROBES)

        if not passes(lo):
            raise ValueError(f"no passing single-index interval at {lo}")
        good, bad = lo, last + 1
        while bad - good > 1:
            mid = (good + bad) // 2
            if passes(mid):
                good = mid
            else:
                bad = mid
        yield good
        lo = good + 1


def write_records(ends):
    for n in LENGTHS:
        for i, cuts in batch.centers(n):
            lo = 0
            for hi in ends:
                print(batch.combined.Record(n, i, lo, hi, cuts).spec())
                lo = hi + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', choices=['endpoints', 'records'])
    args = parser.parse_args()
    if args.output == 'endpoints':
        print(*find_endpoints())
    else:
        ends = Path(__file__).with_name('upper-grid-ends.txt').read_text().split()
        write_records(list(map(int, ends)))


if __name__ == '__main__':
    main()
