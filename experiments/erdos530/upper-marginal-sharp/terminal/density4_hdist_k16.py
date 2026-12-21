"""Checkpoint the K8 first-pass scan at L=6, k=16, and check every chosen wheel pair."""
import argparse
import fcntl
import json
import math
from pathlib import Path
import sys
from time import monotonic
from types import SimpleNamespace
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
# The older chooser parses integer seed arguments at import time.
with patch.object(sys, "argv", sys.argv[:1]):
    import density4_hdist_k8_choose as chooser
    import density4_hdist_k8 as k8

L, K = 6, 16


class CandidateLimit(Exception):
    """The requested prefix of the chooser's grid has been recorded."""


def scan(seed, directory, limit):
    path = directory / f"k16-seed-{seed}.json"
    records = json.loads(path.read_text()) if path.exists() else []
    visited = 0
    chosen_host = None
    evaluator = chooser.ds

    def classify(level, table, k, h, P, layout_seed):
        nonlocal visited, chosen_host
        assert (level, table, k, layout_seed) == (L, "ordinary", K, seed)
        if visited == limit:
            raise CandidateLimit
        if visited < len(records):
            saved = records[visited]
            assert (saved["seed"], saved["h"], saved["P"]) == (seed, h, P)
            visited += 1
            if saved["result"] == "pass":
                # This is the last call row() made when the pass was recorded.
                assert visited == len(records)
                raise CandidateLimit
            return saved["result"], None

        start = monotonic()
        result, data = evaluator.classify(level, table, k, h, P, layout_seed)
        record = dict(seed=seed, h=h, P=P, result=result)
        if data is not None:
            chosen_host, ref, _ = data
            record.update(S=chosen_host["S"], R=chosen_host["R"], quads=len(ref.quads))
        records.append(record)
        temp = path.with_suffix(".tmp")
        temp.write_text(json.dumps(records, indent=2) + "\n")
        temp.replace(path)
        print(f"seed={seed} h={h} P={P} {result} ({monotonic()-start:.1f} s)", file=sys.stderr, flush=True)
        visited += 1
        return result, data

    # row() owns the h/P scan, cutoff, and first-pass rule. Only its candidate
    # evaluator is wrapped, so completed rejections can be returned on resume.
    callbacks = SimpleNamespace(grid=evaluator.grid, classify=classify)
    with patch.object(chooser, "ds", callbacks):
        try:
            chooser.row((L, K, seed))
        except CandidateLimit:
            pass
    return records[:visited], chosen_host


def report(record, host=None):
    h, P, seed = (record[key] for key in ("h", "P", "seed"))
    if host is None:
        host = k8.d4r.make_host(L, "ordinary", K, h, P, seed)
    assert (host["S"], host["R"]) == (record["S"], record["R"])
    pools = k8.hd.pools_of(host)
    count = k8.per_pair_lemma1(pools)
    hist = k8.hs.div_hist(pools)
    assert sum(hist.values()) == count == K * math.comb(6 * host["w"], 2)
    fraction = (count - hist[0]) / count
    mean_span = sum(pool["S"] for pool in pools) / K
    base, corrected, _ = k8.gcd_estimate(pools, host["w"])
    print(f"chosen seed={seed} h={h} P={P} S={host['S']} R={host['R']} quads={record['quads']}")
    print(f"checked pairs={count} max_h6={max(hist)}/{K-1} histogram={dict(sorted(hist.items()))}")
    print(f"frac={fraction:.6f} S_avg={mean_span:.4f} frac*S_avg/k={fraction*mean_span/K:.6f}")
    print(f"sum1/slot={base:.6f} sum1/slot/ln(k)={base/math.log(K):.6f} gcd_estimate={corrected:.6f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=int, choices=range(1, 6))
    parser.add_argument("directory", type=Path, help="directory for per-seed checkpoints")
    parser.add_argument("--limit", type=int, help="stop after this many candidates, including cached ones")
    args = parser.parse_args()
    if args.limit is not None and args.limit <= 0:
        parser.error("--limit must be positive")
    args.directory.mkdir(parents=True, exist_ok=True)
    with (args.directory / f"k16-seed-{args.seed}.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        records, host = scan(args.seed, args.directory, args.limit)
    print(f"L={L} table=ordinary k={K} seed={args.seed}")
    for row in records:
        print(f"h={row['h']} P={row['P']} {row['result']}")
    if records[-1]["result"] == "pass":
        report(records[-1], host)
    else:
        print(f"no pass in {len(records)} completed candidates")


if __name__ == "__main__":
    main()
