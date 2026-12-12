"""Record counts of the plan-93 combined decoder at the four-fifths split's gain (measurement).

Runs plan-93's batch.cover (greedy-by-bisection shift intervals, combined decoder, clipped
lookup rows) on sampled centers, once at the Gap93 gain 271/1000 and once at 2721/10000,
and prints records per center and the least slack.  Only the gain (certificate.BETA, read
by combined.limit) changes; the kernel, table and decoder are plan-93's.
Usage: python3 -B measure.py OUT.tsv LENGTH[:STEP] ...   (STEP = sampled center stride)
"""

import sys
import time
from fractions import Fraction as F
from pathlib import Path

PLAN93 = Path(__file__).resolve().parent.parent / "plan-93"
sys.path.insert(0, str(PLAN93))
import batch  # noqa: E402
import combined  # noqa: E402
import sample as ref  # noqa: E402

C = combined.C
GAINS = (F(271, 1000), F(2721, 10000))


def centers(n, step):
    """All arm pairs a <= b <= 768 with a + b = n (every length), sampled with stride step;
    the extreme centers are always included."""
    all_i = [i for i in range(n // 2 + 1) if n - i <= batch.MAX_ARM]
    pick = set(all_i[::step]) | {all_i[0], all_i[-1]}
    return [i for i in all_i if i in pick], len(all_i)


def main():
    out = Path(sys.argv[1])
    rows = ["n\ti\tcuts\tshifts\tgain\trecords\tmin_slack\tseconds"]
    for arg in sys.argv[2:]:
        n, step = (list(map(int, arg.split(":"))) + [1])[:2]
        picked, total = centers(n, step)
        for gain in GAINS:
            C.BETA = gain
            recs = 0
            fail = 0
            t0 = time.perf_counter()
            for i in picked:
                cuts = batch.cuts_for(i, n - i)
                s = time.perf_counter()
                try:
                    found = list(batch.cover(n, i, cuts))
                except ValueError as e:
                    fail += 1
                    rows.append(f"{n}\t{i}\t{cuts}\t{ref.nshifts(n)}\t{gain}\tFAIL\t{e}\t")
                    continue
                slack = min(combined.limit(n) - c for _, c, _ in found)
                recs += len(found)
                rows.append(f"{n}\t{i}\t{','.join(map(str, cuts))}\t{ref.nshifts(n)}\t{gain}"
                            f"\t{len(found)}\t{slack}\t{time.perf_counter() - s:.2f}")
            print(f"n={n} gain={gain} centers={len(picked)}/{total} records={recs} "
                  f"per_center={recs / max(1, len(picked) - fail):.2f} fails={fail} "
                  f"seconds={time.perf_counter() - t0:.1f}", flush=True)
            out.write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
