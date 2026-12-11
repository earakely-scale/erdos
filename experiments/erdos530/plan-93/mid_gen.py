"""Endpoint lists for EdgeRows lengths 696..1016 (8 | n), one line per center.

Usage: python3 -B mid_gen.py PLAN93_DIR OUTDIR [N ...]
Writes OUTDIR/<n>.txt for each length, one line n:i:e1,...,ek:minslack per center.
mid-ends.txt is the 41 files in increasing n with the slack field dropped (cut -d: -f1-3).
Centers of one length run in increasing i. Each center starts from the previous
center's endpoints (the first one from the shared partition P): at position lo it
tries the next candidate endpoint e >= lo and keeps it if the interval passes,
otherwise binary-searches [lo, e) as batch.cover does. Every emitted interval was
evaluated and passed combined.fast_cost <= combined.limit(n).
"""
import sys
from multiprocessing import Pool
from pathlib import Path
sys.path.insert(0, sys.argv[1])
import combined
import sample as ref
from batch import centers, interval_cost

P = [48, 71, 95, 130, 468, 544, 571, 595, 625, 654]
LAST = 654


def center(n, i, cuts, cand, lim):
    """Greedy from the previous center's endpoints: try the next candidate endpoint, merge
    forward through further candidates while the interval passes, else binary-search."""
    ends, lo, slack, evals = [], 0, None, 0
    while lo <= LAST:
        j = next(k for k, x in enumerate(cand) if x >= lo)
        c = interval_cost(n, i, lo, cand[j], cuts)
        evals += 1
        if c <= lim:
            e = cand[j]
            while j + 1 < len(cand):
                c2 = interval_cost(n, i, lo, cand[j + 1], cuts)
                evals += 1
                if c2 > lim:
                    break
                j, e, c = j + 1, cand[j + 1], c2
        else:
            good_cost = interval_cost(n, i, lo, lo, cuts)
            evals += 1
            if good_cost > lim:
                raise ValueError(f"single index {lo} fails at {(n, i, cuts)}")
            good, bad = lo, cand[j]
            while bad - good > 1:
                mid = (good + bad) // 2
                cm = interval_cost(n, i, lo, mid, cuts)
                evals += 1
                if cm <= lim:
                    good, good_cost = mid, cm
                else:
                    bad = mid
            e, c = good, good_cost
        ends.append(e)
        slack = lim - c if slack is None else min(slack, lim - c)
        lo = e + 1
    return ends, slack, evals


def length(args):
    n, outdir = args
    lim = combined.limit(n)
    assert ref.nshifts(n) == LAST + 1
    cand, lines, evals = P, [], 0
    for i, cuts in centers(n):
        ends, slack, ev = center(n, i, cuts, cand, lim)
        evals += ev
        lines.append(f"{n}:{i}:{','.join(map(str, ends))}:{slack}")
        cand = ends
    (Path(outdir) / f"{n}.txt").write_text("\n".join(lines) + "\n")
    return n, len(lines), evals


def main():
    outdir = Path(sys.argv[2])
    outdir.mkdir(exist_ok=True)
    ns = [int(x) for x in sys.argv[3:]] or list(range(696, 1017, 8))
    ns = [n for n in ns if not (outdir / f"{n}.txt").exists()]
    with Pool(4) as pool:
        for n, cnt, ev in pool.imap_unordered(length, [(n, outdir) for n in ns]):
            print(n, cnt, "centers", ev, "evals", flush=True)


if __name__ == "__main__":
    main()
