"""Erdős #530: NOH6 cross-pool region loads at L=6 as the pool count grows.

Default: all four rows, seeds 1..30. An optional k and optional seeds select
a subset. NPROC controls workers. Timing measurements go to stderr.
"""
import argparse
import os
import resource
import sys
from collections import Counter
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parent))
# CROSS reads two positional arguments at import time.
argv, sys.argv = sys.argv, sys.argv[:1]
try:
    import density4_noh6_cross as cross
finally:
    sys.argv = argv

LEVEL = 6
P_BY_K = {2: 4608, 4: 9216, 8: 9216, 16: 9216}
SEEDS = range(1, 31)


def direct_survey(host, k):
    """Use all actual region differences, including inter-record differences."""
    counts = cross.split.region_differences(host)
    centres = [cross.mono.ap_centres(pos) for pos in cross.mono.pos_lists(host, k)]
    positive = peak_cross = peak_load = 0
    for row in host["rows"]:
        _, j, p = host["kind"][row[0]]
        for a, b in combinations(range(6), 2):
            e = row[b] - row[a]
            extra = sum(c[e] for i, c in enumerate(counts) if i != j)
            load = host["w"] - 1 + 2 * centres[j][p] + ((a, b) in cross.EDGE_IDX) + extra
            positive += extra > 0
            peak_cross = max(peak_cross, extra)
            peak_load = max(peak_load, load)
    return dict(pos=positive, mx_extra=peak_cross, mx_load=peak_load,
                maxA=max(max(c.values()) for c in centres)), counts


def measure(job):
    k, seed = job
    P = P_BY_K[k]
    stats = []
    for name, draw in cross.RULES:
        start = monotonic()
        host = cross.build(LEVEL, k, P, seed, draw)
        built = monotonic()
        build_rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        labels = host["labels"]
        spans = [d[-1] for d in labels]
        ordered = [(i, j) for i in range(k) for j in range(k) if i != j]
        exceptions = [(i, j) for i, j in ordered if spans[j] >= 69 * (spans[i] + 1)]
        if exceptions:
            st, counts = direct_survey(host, k)
        else:
            # CROSS checks the width hypothesis and verifies the closed form
            # against region_differences on every same-position wheel pair.
            st, _, counts = cross.survey(host, k)
        print(f"k={k} seed={seed} {name} build={built-start:.2f}s "
              f"rss={build_rss} survey={monotonic()-built:.2f}s "
              f"rss={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss} KiB",
              file=sys.stderr, flush=True)
        if stats:
            assert labels == first_labels and counts == first_counts
            assert st["maxA"] <= 1
        else:
            first_labels, first_counts = labels, counts
        stats.append(st)
    cross.POOL_CACHE.clear()
    a, m = stats
    assert a["pos"] == m["pos"] and a["mx_extra"] == m["mx_extra"]
    ratios = {(i, j) for i, j in ordered if spans[j] >= 10 * spans[i]}
    diffs = [cross.d4r.diffs(d) for d in labels]
    firing = {(i, j) for i, j in ordered if any(counts[i][e] for e in diffs[j])}
    assert firing <= ratios and bool(firing) == bool(a["pos"])
    assert len(set.union(*diffs)) == 15 * k
    assert host["T"] == 36 and host["w"] == 33
    return (k, seed, max(spans), min(spans), len(ratios), len(firing), exceptions,
            a["pos"], a["mx_extra"], a["mx_load"], m["mx_load"])


def report(k, results, n):
    print(f"L={LEVEL} k={k} P={P_BY_K[k]} w=33 T=36")
    print("seed | Smax/Smin | ordered ratio>=10 | ordered firing | positive wheel pairs "
          "| max cross | max load NOH6 | max load +mid | width exceptions (i,j)")
    hist = Counter()
    positives = total_pairs = max_cross = bad_a = bad_m = via = 0
    mid_max = 0
    for _, seed, hi, lo, ratios, firing, exc, pos, extra, a, m in results:
        print(f"{seed:2} | {hi}/{lo} | {ratios} | {firing} | {pos} | {extra} | {a} | {m} | {exc}", flush=True)
        hist[ratios, bool(pos)] += 1
        positives += pos > 0
        total_pairs += pos
        max_cross = max(max_cross, extra)
        bad_a += a >= 36
        bad_m += m >= 36
        via += m >= 36 and extra > 0
        mid_max = max(mid_max, m)
    assert via == bad_m
    print("SUMMARY L k | positive seeds | positive wheel pairs | max cross | NOH6 >=T "
          "| +mid >=T | +mid >=T via cross | +mid max load - T")
    print(f"{LEVEL} {k} | {positives}/{n} | {total_pairs} | {max_cross} | {bad_a}/{n} | "
          f"{bad_m}/{n} | {via} | {mid_max-36:+d}")
    print("ordered ratio>=10 : positive seeds / all seeds with this count")
    for count in sorted({count for count, _ in hist}):
        yes = hist[count, True]
        print(f"{count} : {yes}/{yes + hist[count, False]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="?", choices=P_BY_K)
    parser.add_argument("seeds", type=int, nargs="*")
    args = parser.parse_args()
    rows = [args.k] if args.k else list(P_BY_K)
    seeds = args.seeds or SEEDS
    workers = int(os.environ.get("NPROC", "2"))
    with Pool(workers) as pool:
        for k in rows:
            results = pool.imap(measure, [(k, s) for s in seeds], chunksize=1)
            report(k, results, len(seeds))


if __name__ == "__main__":
    main()
