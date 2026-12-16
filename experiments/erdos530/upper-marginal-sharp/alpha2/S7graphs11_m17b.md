# S7 on eleven-vertex graphs with seventeen edges, part B

**[Exact computation]** On all eight graphs in part B, the maximum full-support split average of $B$ over all edge priority orders and intersections is **2**. With intersection $I$ fixed, a split assigns each vertex outside $I$ to exactly one of the two retained sets. The average gives all $2^{11-|I|}$ assignments equal weight. Graph numbers follow the eleven-vertex census. [Census](S7graphs11.md)

| Survey graph | graph6 | Runs | Prefix nodes | Maximum split average of $B$ | CPU seconds |
|---:|:---|---:|---:|---:|---:|
| 2 | <code>J_CaKOKKXd?</code> | 8/8 | 1,637,329,562 | 2 | 1,893.23 |
| 5 | <code>J??ZCr_EbG_</code> | 8/8 | 633,610,981 | 2 | 881.94 |
| 8 | <code>JW?G_KXPkq?</code> | 8/8 | 1,758,666,294 | 2 | 2,213.45 |
| 11 | <code>JG?e?s[FCB_</code> | 8/8 | 2,552,165,571 | 2 | 2,606.41 |
| 14 | <code>JG??DC]VC{?</code> | 8/8 | 1,329,277,044 | 2 | 1,653.18 |
| 19 | <code>JG?aooW`[J?</code> | 8/8 | 1,698,093,382 | 2 | 1,898.71 |
| 20 | <code>JG??@LWfc{?</code> | 8/8 | 1,625,154,816 | 2 | 2,174.22 |
| 23 | <code>JB??@?Nbu[?</code> | 8/8 | 2,355,913,229 | 2 | 2,511.45 |

**[Proved from the computation]** For every vertex priority order, $B$ bounds the number $|K|$ of common pivots in each split. Averaging gives S7 on full support. Locality reduces proper supports to induced graphs on at most ten vertices, which the bipartite argument and the smaller census cover. Thus S7 holds for every edge-first priority rule on all eight graphs in part B, and the rank inequality $x(V)=\sum_v\rho_v\gamma_v^2\le2$ holds on their complements for all independent retention vectors and randomized maximum-cardinality rules. [S7 and the rank reduction](S7graphs.md) · [Ten-vertex census](S7graphs10.md)

The 64 completed chunks account for 13,590,210,879 prefix visits and 15,832.60 CPU seconds. The accepted cache supplies chunk 0 of graphs #5 and #14. The part B file supplies the other 62 chunks. For every representative pair consisting of an intersection and a disjoint first edge, the C checker verifies coverage of exactly $16!$ orders of the remaining edges. For each completed graph, the survey recomputes the split sum for the disjoint intersection and edge order printed in the log. [Official survey and fresh replays](logs/s7_graphs11_m17b.log) · [Additional cache rows](logs/s7_graphs11_m17b.jsonl)

## Reproduction

Run these commands from the directory containing this report. Each graph6 argument is single-quoted. The checker requires assertions.

```sh
s7tmp=$(mktemp -d)
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o "$s7tmp/s7"
cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17b.jsonl > "$s7tmp/cache.jsonl"
python3 -IB s7_graphs.py survey "$s7tmp/s7" --max-n 11 --min-n 11 --max-m 17 \
    --graphs 'J_CaKOKKXd?' 'J??ZCr_EbG_' 'JW?G_KXPkq?' 'JG?e?s[FCB_' \
             'JG??DC]VC{?' 'JG?aooW`[J?' 'JG??@LWfc{?' 'JB??@?Nbu[?' \
    --jobs 2 --cache "$s7tmp/cache.jsonl"
```

To recompute the 62 additional runs, initialize the cache with `cp logs/s7_graphs11.jsonl "$s7tmp/cache.jsonl"` and run the same eight-graph survey.

Two fresh runs, each with its own empty cache, reproduced every cached result field except CPU time. The log prints both records and the witness checks.

```sh
python3 -IB s7_graphs.py survey "$s7tmp/s7" --max-n 11 --min-n 11 --graphs 'J??ZCr_EbG_' --chunks 6 --cache "$s7tmp/fresh5.jsonl"
python3 -IB s7_graphs.py survey "$s7tmp/s7" --max-n 11 --min-n 11 --graphs 'J_CaKOKKXd?' --chunks 1 --cache "$s7tmp/fresh2.jsonl"
python3 - "$s7tmp" <<'PY'
import json
import sys
from pathlib import Path

folder = Path(sys.argv[1])

def records(name):
    results = {}
    for line in (folder / name).read_text().splitlines():
        row = json.loads(line)
        del row["result"]["cpu"]
        results[row["key"]] = row["result"]
    return results

saved = records("cache.jsonl")
for name in ("fresh5.jsonl", "fresh2.jsonl"):
    fresh = records(name)
    assert len(fresh) == 1
    for key, result in fresh.items():
        assert result == saved[key], key
        print(key, "matches")
PY
```

For background on Erdős #530, the offline collection includes Phal–Gemini’s upper bound and Bailleul–Riblet’s compression lower bound. The October 2026 sidon-palomar report gives the earliest proof of the coefficient $2/(3\sqrt3)$ in the collection, followed by Park’s proof. [Phal–Gemini, Formal Conjectures PR 8984](https://github.com/google-deepmind/formal-conjectures/pull/8984) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [sidon-palomar](https://github.com/xinjiegit/sidon-palomar) · [Park](https://doi.org/10.5281/zenodo.24528338)
