# S7 on eleven vertices, $m=19$, part D: the 2 graphs

This is part D of the eleven-vertex follow-up to [S7graphs11.md](S7graphs11.md) (task t-f2fc0f8ef3). It covers the two eleven-vertex graphs with odd girth at least seven and 19 edges, numbered as in [S7graphs11.md § Not finished](S7graphs11.md): #1 `` Jk???{]J`[? `` and #2 `JW??ww[O{w?`.

All 64 runs (32 chunks per graph, $k=2^{19-14}$) use **threshold mode at $T=2$** ([S7threshold.md](S7threshold.md), `--threshold 2`, scaled 4096), as parts E, F and G did for their $m=18$ graphs. The task's creator approved threshold mode and the labels of [S7graphs11_m18e.md](S7graphs11_m18e.md) for this part (swarm messages 47524, 47530). Each chunk was run as **sub-runs**, the same C `threshold 4096` mode on a partition of the chunk's pattern list, and the creator approved that too (47676). Exact mode had not finished #1's or #2's chunks 1, 2 and 3 within a turn (swarm message 45671), and even at $T=2$ #2's chunk 2 holds one pattern (line `0 4`) of 1,302 CPU-s, which no turn on this host could run in one piece. That pattern was split inside the C search with the `prefix T r` mode of [S7prefix.md](S7prefix.md) (t-46df7e7f2a), as 50 prefix lines (§ Method).

**[Exact computation via threshold mode, T=4096, S7threshold.md Claim]** For both graphs, all 32 chunks are covered, and every run reports `above=0`. By S7threshold.md's Claim (a)/(b), each chunk's largest off-top split average is at most 2. By its step "Use for S7", each graph has $\max B=2$, the same conclusion as an exact survey row.

**[Proved from the computation, via S7graphs.md]** So Conjecture S7 holds for these 2 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for both. It holds at every retention vector and for randomized maximum-cardinality rules. No run found $B>2$, so no exact $|K|$ follow-up is needed.

With the $m\le16$ survey and parts A–G, this completes all 1094 eleven-vertex graphs with odd girth at least seven. This part does not edit [S7graphs11.md](S7graphs11.md) or ROADMAP.md, as the task asks. A later change can record the $m=19$ result there.

## Results [exact computation via threshold mode]

Per graph, from the survey row in [logs/s7_graphs11_m19.log](logs/s7_graphs11_m19.log) and the sub-run check at its end.

| # | graph6 | aut | edge-order orbits | pattern orbits | runs | sub-runs | prefix nodes | max $B$ | CPU-s | status |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|--:|:--|
| #1 | `` Jk???{]J`[? `` | 48 | 2,534,272,925,184,000 | 708 | 32 T4096 | 256 | 6,731,866,509 | 2 | 4,787.1 | [exact computation via threshold mode, T=4096, S7threshold.md Claim] |
| #2 | `JW??ww[O{w?` | 72 | 1,689,515,283,456,000 | 604 | 32 T4096 | 267 (sub 0/19 of chunk 2 = 50 prefix lines) | 8,687,850,911 | 2 | 6,985.1 | [exact computation via threshold mode, T=4096, S7threshold.md Claim] |
| **total** | **2 graphs** | | **4,223,788,208,640,000** | **1,312** | **64** | **523** | **15,419,717,420** | **2** | **11,772.2** | |

"Prefix nodes" and "CPU-s" are sums over the chunk runs, and each chunk run is the sum of its sub-runs (§ Method). CPU was measured on a shared 4-core host at load 11–26, so it is a measurement only. It counts only the sub-runs used. Sub-runs cut off by a turn's timeout cached nothing and are not counted. Nor are #2 chunk 2's seven 8-way sub-runs, which were replaced by the 19-way split. #2 chunk 2's sub-run 0/19 counts the 50 prefix lines' summed CPU (1,302.3 s). #1's exact chunk-0 run (in the committed cache, 290.7 CPU-s) is not used either. The $T=2$ runs give no witness, and S7 needs none: $\max B=2$ comes from the "Use for S7" step.

**Per chunk:** the chunk line's `above`, prefix nodes and CPU-s, read from [logs/s7_graphs11_m19.jsonl](logs/s7_graphs11_m19.jsonl), with the number of sub-runs it sums.

#1 `` Jk???{]J`[? ``

| chunk | sub-runs | above | prefix nodes | CPU-s |
|--:|--:|:-:|--:|--:|
| 0 | 8 | 0 | 317,374,019 | 132.1 |
| 1 | 8 | 0 | 235,313,146 | 103.5 |
| 2 | 8 | 0 | 393,805,242 | 437.6 |
| 3 | 8 | 0 | 348,230,853 | 526.9 |
| 4 | 8 | 0 | 179,320,960 | 88.7 |
| 5 | 8 | 0 | 360,813,040 | 230.9 |
| 6 | 8 | 0 | 118,116,825 | 46.3 |
| 7 | 8 | 0 | 232,983,604 | 90.1 |
| 8 | 8 | 0 | 191,336,024 | 76.8 |
| 9 | 8 | 0 | 102,511,176 | 36.6 |
| 10 | 8 | 0 | 62,681,702 | 17.8 |
| 11 | 8 | 0 | 82,605,707 | 30.8 |
| 12 | 8 | 0 | 235,279,469 | 105.3 |
| 13 | 8 | 0 | 283,098,473 | 213.9 |
| 14 | 8 | 0 | 223,067,634 | 144.6 |
| 15 | 8 | 0 | 279,624,888 | 180.9 |
| 16 | 8 | 0 | 106,808,047 | 49.3 |
| 17 | 8 | 0 | 413,928,786 | 694.7 |
| 18 | 8 | 0 | 337,181,147 | 395.5 |
| 19 | 8 | 0 | 395,466,695 | 248.7 |
| 20 | 8 | 0 | 114,818,995 | 47.4 |
| 21 | 8 | 0 | 32,526,117 | 7.6 |
| 22 | 8 | 0 | 109,297,400 | 83.7 |
| 23 | 8 | 0 | 410,548,216 | 219.7 |
| 24 | 8 | 0 | 149,493,125 | 60.6 |
| 25 | 8 | 0 | 47,172,191 | 9.6 |
| 26 | 8 | 0 | 149,820,467 | 60.9 |
| 27 | 8 | 0 | 265,688,201 | 215.2 |
| 28 | 8 | 0 | 234,222,162 | 126.1 |
| 29 | 8 | 0 | 165,650,236 | 57.8 |
| 30 | 8 | 0 | 79,353,084 | 20.4 |
| 31 | 8 | 0 | 73,728,878 | 27.2 |
| **all 32** | | | **6,731,866,509** | **4,787.1** |

#2 `JW??ww[O{w?`

| chunk | sub-runs | above | prefix nodes | CPU-s |
|--:|--:|:-:|--:|--:|
| 0 | 8 | 0 | 236,549,733 | 86.5 |
| 1 | 8 | 0 | 237,566,933 | 86.1 |
| 2 | 19 | 0 | 753,473,153 | 1,416.9 |
| 3 | 8 | 0 | 211,751,879 | 426.0 |
| 4 | 8 | 0 | 447,079,946 | 293.5 |
| 5 | 8 | 0 | 104,512,574 | 44.8 |
| 6 | 8 | 0 | 115,066,633 | 46.0 |
| 7 | 8 | 0 | 242,681,348 | 172.8 |
| 8 | 8 | 0 | 154,033,673 | 52.4 |
| 9 | 8 | 0 | 208,581,086 | 90.1 |
| 10 | 8 | 0 | 149,915,445 | 148.7 |
| 11 | 8 | 0 | 107,331,216 | 39.1 |
| 12 | 8 | 0 | 149,393,246 | 109.5 |
| 13 | 8 | 0 | 175,484,312 | 167.1 |
| 14 | 8 | 0 | 201,863,387 | 64.9 |
| 15 | 8 | 0 | 29,775,121 | 9.6 |
| 16 | 8 | 0 | 169,210,801 | 98.1 |
| 17 | 8 | 0 | 142,032,960 | 79.2 |
| 18 | 8 | 0 | 542,403,834 | 399.0 |
| 19 | 8 | 0 | 370,349,495 | 275.5 |
| 20 | 8 | 0 | 175,369,182 | 85.8 |
| 21 | 8 | 0 | 213,903,382 | 90.9 |
| 22 | 8 | 0 | 420,378,506 | 165.0 |
| 23 | 8 | 0 | 291,798,796 | 117.3 |
| 24 | 8 | 0 | 804,147,920 | 1,020.3 |
| 25 | 8 | 0 | 356,610,979 | 298.1 |
| 26 | 8 | 0 | 335,892,892 | 407.2 |
| 27 | 8 | 0 | 96,863,070 | 31.7 |
| 28 | 8 | 0 | 364,856,045 | 157.2 |
| 29 | 8 | 0 | 460,899,517 | 356.5 |
| 30 | 8 | 0 | 172,057,757 | 47.0 |
| 31 | 8 | 0 | 246,016,090 | 102.3 |
| **all 32** | | | **8,687,850,911** | **6,985.1** |

**Cost [measurement].** The sub-runs used took 11,772.2 CPU-s in all: 4,787.1 for #1 and 6,985.1 for #2. The #2 figure includes 1,302.3 CPU-s for the 50 prefix lines of `0 4`, the costliest single pattern. The next costliest sub-runs were `JW??ww[O{w?` 24/32 sub 0/8 (976.5), `` Jk???{]J`[? `` 17/32 sub 3/8 (687.9), `` Jk???{]J`[? `` 3/32 sub 0/8 (494.7), `` Jk???{]J`[? `` 2/32 sub 1/8 (411.6). Load on the host ran from 11 to 26 on 4 cores, so each process got roughly 0.15–0.35 core. S7graphs11.md § Not finished projected about $9\cdot10^3$ CPU-s for #1 (exact mode, from chunk 0), and the founder's measurement (swarm message 45334) projected about $3.3\cdot10^3$ for #2. Those projections were for exact mode and from chunk 0 only.

## Method

The driver is that of [S7graphs11.md](S7graphs11.md) and [S7threshold.md](S7threshold.md), and this part changes no script: `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty. All sub-runs used the binary built from main's `s7_graphs.c` as of b21b41f1, before t-46df7e7f2a. It is byte-identical to a fresh build of that source. The 50 prefix lines used the binary built from main's current `s7_graphs.c` (924d09ca, sha256 `eb44ee1c…`), which adds only the `prefix` mode. S7prefix.md's regression test shows that its `threshold`, `survey`, `evaluate` and `scores` output is identical to the old binary's apart from cpu. Both were built with `cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c`, without `NDEBUG`. So the per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active, and in prefix mode so is the per-line assertion that they add up to $(m-1-r)!$.

**Sub-runs.** The survey's run for chunk $j$ of a graph is the C `threshold 4096` mode on the pattern list `part = reps[j::32]`, with `reps = s7_graphs.pattern_orbits(adj)[0]`. Sub-run $s$ of $S$ is the same C mode, called through `s7_graphs.run_chunk`, on `part[s::S]`. Its result is appended under the key `<g6> j/32 T4096 sub s/S` as soon as it finishes. A turn's timeout then loses only the sub-runs in flight. $S=8$ for every chunk except #2's chunk 2, which uses $S=19$ (one pattern per sub-run). Its pattern 0 is the costly one: the 8-way sub-run holding it did not finish in 44 minutes, and the 19-way sub-run 0 (that pattern alone, line `0 4`: $I=\emptyset$, top edge 4 $=(3,6)$) did not finish in 48 or 49 minutes either, three times at about 0.25 core. It was therefore run as prefix lines (next paragraph).

**Prefix lines for #2 chunk 2, sub-run 0/19.** The C `prefix T r` mode of t-46df7e7f2a ([S7prefix.md](S7prefix.md)) runs one pattern line `I e_0` restricted to the tails whose next $r$ edges are $e_1,\dots,e_r$, at incumbent $T$, and reports the threshold-mode fields. Pattern `0 4` ran as 50 lines at $T=4096$: `0 4 e1` ($r=1$) for the 16 values $e_1\notin\{4,7,16\}$, and `0 4 e1 e2` ($r=2$) for $e_1\in\{7,16\}$ and the 17 values $e_2\notin\{4,e_1\}$ each. A Knuth random-probe estimate put about 40% of the pattern's work under each of $e_1=7$ and $e_1=16$, hence the finer split there. By S7prefix.md's Claim (applied once at depth 1 and, for $e_1\in\{7,16\}$, to the $r=1$ line's tails), these 50 lines partition the $18!$ tails of `0 4`, and since every line reports `above=0`, no tail has $B\cdot2^{11}>4096$. All 50 results are in [logs/s7_graphs11_m19.jsonl](logs/s7_graphs11_m19.jsonl), under the keys `JW??ww[O{w? 2/32 T4096 sub 0/19 prefix 0 4 e1 [e2]`. The sub-run line `JW??ww[O{w? 2/32 T4096 sub 0/19` is derived from them by `prefix_combine.py`: requests 1, tails $18!$ (the sum), cpu the sum, and nodes by S7prefix.md's node relation for this mixed family. The root is visited once per line (once in the whole run), and the depth-1 nodes $e_1=7$ and $e_1=16$ once per $r=2$ line (once in the whole run), so nodes$_{\text{whole}}=\sum\text{nodes}-49-2\cdot16$. Here $\sum$nodes $=547{,}897{,}134$, so the sub-run line has 547,897,053 nodes, and its cpu is 1,302.3 s. The heaviest lines were `0 4 7 16` and `0 4 16 7`, at about 214 CPU-s each. Every other node lies below exactly one line's prefix, and every line has at least 2 nodes, so the root is not a stop. `prefix_mixed_test.py` checks this mixed relation against whole `threshold 4096` runs on the light pattern `25 15` of the same graph (whole 67,636 nodes) with splits $\{7,16\}$ (50 lines) and $\{0,3,12\}$ (66 lines): both derived counts equal 67,636 ([logs/s7_graphs11_m19.log](logs/s7_graphs11_m19.log), end). The derived line carries a `via` field naming the prefix lines.

**Why a chunk run is the sum of its sub-runs.** In threshold mode the C search starts with the incumbent `best_scaled` $=T$. It raises it only when a tail beats $T$, and that run would then report `above=1`. In every sub-run here, `above=0`, so `best_scaled` stays $T$ throughout. The search of one pattern (`visit` and its prunes `upper_scaled <= best_scaled`) depends only on the pattern and `best_scaled`. So a whole-chunk run is the concatenation of its patterns' searches, all at incumbent $T$. Its requests, tails and nodes are the sums over any partition of its pattern list; only `cpu` differs. The chunk line `<g6> j/32 T4096` in the jsonl is exactly this sum. That is also the key the survey's `--threshold 2` reads, so the survey replays both rows from the cache (§ Checks). The sums were checked against whole-chunk runs:
- **$m=19$:** the whole-chunk $T=2$ runs `JW??ww[O{w? 0/32` (236,549,733 nodes) and `` Jk???{]J`[? 1/32 `` (235,313,146) in [logs/s7_threshold_timing.jsonl](logs/s7_threshold_timing.jsonl) equal the sums of their 8 sub-runs here.
- **$m=17$:** `J??HhjGqF_?` chunks 2, 4 and 7 of 8 at $T=2$, split 3 ways, sum to the whole-run nodes in the same log (780,226, 941,438 and 587,735).
- **Inside this part:** #2 chunk 2's 8-way sub-runs 1, 3, 4 and 5 (patterns {1, 9, 17}, {3, 11}, {4, 12}, {5, 13}) equal the sums of the matching 19-way singletons, e.g. 115,823,645 = 99,316,439 + 36 + 16,507,170.
- **Fresh check (crit 3):** #1 `--chunks 10` and #2 `--chunks 5` were rerun as whole chunks through the survey (`--threshold 2 --jobs 1`, empty caches). Every field except cpu equals the summed chunk line: nodes 62,681,702 and 104,512,574, cpu 17.5 and 44.4 fresh against 17.8 and 44.8 summed.
The sub-run driver, the prefix-line combiner and the check are given below (§ Scripts). They only import `s7_graphs.py`, call the C binary and read or append cache files.

**Commands.** All from `alpha2/`. The sub-run cache began empty. Over 4 turns (2026-12-16 13:12 to 16:31 UTC), each command ran under a timeout and resumed from the sub-run cache.

```sh
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
D=<dir with subchunk.py, batch.py, prefix_combine.py, build_m19.py, check_m19.py>
# 8-way sub-runs of every chunk but #2's chunk 2 (resumable; jobs 2-4 per lane)
SPECS=(); for c in $(seq 0 31); do SPECS+=("Jk???{]J\`[?:$c"); [ $c -ne 2 ] && SPECS+=("JW??ww[O{w?:$c"); done
python3 -IB $D/batch.py . $TMPDIR/s7-graphs 4096 8 $TMPDIR/sub.jsonl 3 "${SPECS[@]}"
# #2's chunk 2: one pattern per sub-run
python3 -IB $D/subchunk.py . $TMPDIR/s7-graphs 'JW??ww[O{w?' 2 32 4096 19 $TMPDIR/sub.jsonl --subs $(seq 1 18) --jobs 2
# ... its sub-run 0 (line `0 4`) as 50 prefix lines, main's s7_graphs.c at 924d09ca (one C run per line)
ADJ="11 1028 516 3 1472 1472 1472 568 568 568 450 57"
for e1 in 0 1 2 3 5 6 8 9 10 11 12 13 14 15 17 18; do
  echo "r=1 line=0 4 $e1 | $(echo "0 4 $e1" | $TMPDIR/s7-graphs prefix 4096 1 $ADJ)" >> $TMPDIR/prefix.txt; done
for e1 in 7 16; do for e2 in $(seq 0 18); do [ $e2 -ne 4 ] && [ $e2 -ne $e1 ] &&
  echo "r=2 line=0 4 $e1 $e2 | $(echo "0 4 $e1 $e2" | $TMPDIR/s7-graphs prefix 4096 2 $ADJ)" >> $TMPDIR/prefix.txt; done; done
python3 -I $D/prefix_combine.py . $TMPDIR/prefix.txt $TMPDIR/prefix.jsonl >> $TMPDIR/sub.jsonl   # derived sub 0/19 line
# chunk lines + sub-run lines -> the committed jsonl; then the check and the survey row
python3 -I $D/build_m19.py $TMPDIR/sub.jsonl logs/s7_graphs11_m19.jsonl $TMPDIR/prefix.jsonl
cat logs/s7_graphs11.jsonl logs/s7_graphs11_m19.jsonl > $TMPDIR/replay.jsonl
python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 19 \
  --graphs 'Jk???{]J`[?' 'JW??ww[O{w?' --threshold 2 --jobs 4 --cache $TMPDIR/replay.jsonl
python3 -I $D/check_m19.py . logs/s7_graphs11_m19.jsonl --prefix logs/s7_graphs11_m19.jsonl
```

The prefix lines ran in parallel (6 at a time, each line its own C run, appended as it finished), in the order heavy groups first. The loops above give the same lines one by one.

[logs/s7_graphs11_m19.jsonl](logs/s7_graphs11_m19.jsonl) has 637 lines: the 523 sub-run lines used (256 of #1, 248 + 19 of #2), in the order they finished, then the 50 prefix lines `JW??ww[O{w? 2/32 T4096 sub 0/19 prefix 0 4 e1 [e2]`, then the 64 chunk lines `<g6> j/32 T4096`. Every key belongs to one of the 2 graphs, no key repeats, and none is in `logs/s7_graphs11.jsonl`. [logs/s7_graphs11_m19.log](logs/s7_graphs11_m19.log) is the survey command above over the replay cache, which started no run. The sub-run check and the fresh check follow it.

## Checks [computation]

- **Sub-run check** (`check_m19.py`, output in the log): for each graph and chunk $j$, the sub-runs present are all $S$ of one size $S$. Each has `threshold` 4096, `above` 0, `denom` 2048, requests $=|$`part[s::S]`$|$ and tails $=$ requests $\times18!$. The chunk line equals their sum in requests, tails and nodes, and in cpu up to rounding. Per graph the chunk lines' requests add up to the pattern orbits and the tails to patterns $\times18!$. With `--prefix` it also runs `prefix_combine.py --check`, which re-derives #2's `2/32 T4096 sub 0/19` line from the 50 prefix keys: they are exactly the 16 $r=1$ and 34 $r=2$ lines above, each with `above=0`, `threshold` 4096, `denom` 2048, requests 1, tails $17!$ or $16!$, and at least 2 nodes. The pattern is `reps[2::32][0::19]` $=$ `(0, 4)`, and the adjacency in the C command is the decoded graph6. It prints `m19 check: OK`.
- **Replay:** with `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m19.jsonl` as the cache, the survey with `--graphs` and the 2 ids and `--threshold 2` prints both rows without starting a run. They match the log apart from CPU and the header. The log's rows are themselves this replay, and its header records that the replay cache had the same number of lines before and after (no run started).
- **Fresh check:** #1 `--chunks 10` and #2 `--chunks 5` were rerun as whole chunks through the survey (`--threshold 2 --jobs 1`, empty caches). Every field except cpu equals the summed chunk line: nodes 62,681,702 and 104,512,574, cpu 17.5 and 44.4 fresh against 17.8 and 44.8 summed. The commands, logs and both jsonl lines are at the end of the log.
- **Mixed prefix relation:** `prefix_mixed_test.py` (§ Scripts), on `JW??ww[O{w?` pattern `25 15` with splits {7, 16} and {0, 3, 12}: derived nodes 67,636 both times, equal to the whole `threshold 4096` run; tails $18!$; all `above=0`. Output in the log.
- **Files:** only the 3 new files; `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty.
- `scripts/check.sh --changed` passes (no Lean module changed).

## Scripts

### subchunk.py

Sub-run driver: one chunk as S sub-runs (and `--combine`).

```python
"""Split one threshold-mode survey run (graph, chunk j/k) into S sub-runs.

Usage (run with python3 -IB from anywhere):
  subchunk.py ALPHA2_DIR BINARY GRAPH6 J K T S SUBCACHE [--subs s ...] [--jobs N]
  subchunk.py ALPHA2_DIR BINARY GRAPH6 J K T S SUBCACHE --combine

The chunk's pattern list is exactly the survey's reps[J::K] (s7_graphs.pattern_orbits);
sub-run s gets part[s::S].  Each sub-run is the unchanged C `threshold T` mode on that
sub-list, appended to SUBCACHE as soon as it finishes (key "<g6> J/K TT sub s/S").

--combine checks that all S sub-runs are present, that each reports above=0, and that
the sub-lists partition the chunk; it then prints the fields the whole-chunk run would
print.  With above=0 in every sub-run the incumbent stays at T throughout, and the C
search of each pattern depends only on (pattern, incumbent), so requests, tails and
nodes are sums over the sub-runs (cpu is the sum of the sub-run CPUs).
"""
import json
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path


def decode_graph6(s):
    n = ord(s[0]) - 63
    bits = "".join(format(ord(c) - 63, "06b") for c in s[1:])
    adj = [0] * n
    k = 0
    for j in range(n):
        for i in range(j):
            if bits[k] == "1":
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    return adj


def main():
    args = sys.argv[1:]
    alpha2, binary, g6, j, k, t, s_count, subcache = args[:8]
    rest = args[8:]
    j, k, t, s_count = int(j), int(k), int(t), int(s_count)
    sys.path.insert(0, alpha2)
    import s7_graphs as S7
    adj = decode_graph6(g6)
    assert S7.graph6(adj) == g6, "graph6 round trip"
    n, m = len(adj), len(S7.edges(adj))
    reps = S7.pattern_orbits(adj)[0]
    kk = min(S7.chunks_for(m), len(reps))
    assert kk == k, (kk, k)
    part = reps[j::k]
    subs_all = [part[s::s_count] for s in range(s_count)]
    assert sorted(x for sub in subs_all for x in sub) == sorted(part)
    base = f"{g6} {j}/{k} T{t}"
    path = Path(subcache)
    cache = {}
    if path.exists():
        for line in path.read_text().splitlines():
            r = json.loads(line)
            cache[r["key"]] = r["result"]
    if "--combine" in rest:
        results = [cache[f"{base} sub {s}/{s_count}"] for s in range(s_count)]
        for sub, r in zip(subs_all, results):
            assert r["threshold"] == str(t) and r["above"] == "0", r
            assert int(r["requests"]) == len(sub)
            assert int(r["denom"]) == 1 << n
        total = {
            "requests": str(sum(int(r["requests"]) for r in results)),
            "tails": str(sum(int(r["tails"]) for r in results)),
            "nodes": str(sum(int(r["nodes"]) for r in results)),
            "threshold": str(t), "above": "0", "denom": str(1 << n),
            "cpu": "%.6f" % sum(float(r["cpu"]) for r in results),
        }
        assert int(total["requests"]) == len(part)
        import math
        assert int(total["tails"]) == len(part) * math.factorial(m - 1)
        print(json.dumps({"key": base, "result": total}))
        return
    jobs = 1
    subs = list(range(s_count))
    if "--jobs" in rest:
        jobs = int(rest[rest.index("--jobs") + 1])
    if "--subs" in rest:
        i = rest.index("--subs") + 1
        subs = []
        while i < len(rest) and not rest[i].startswith("--"):
            subs.append(int(rest[i]))
            i += 1
    todo = [s for s in subs if f"{base} sub {s}/{s_count}" not in cache]
    out = open(path, "a")

    def task(s):
        key = f"{base} sub {s}/{s_count}"
        return key, S7.run_chunk(binary, adj, subs_all[s], None, key, t)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for fut in as_completed([pool.submit(task, s) for s in todo]):
            key, result = fut.result()
            out.write(json.dumps({"key": key, "result": result}) + "\n")
            out.flush()
            print(key, result, flush=True)
    out.close()


if __name__ == "__main__":
    main()
```

### batch.py

Many chunks' sub-runs in one worker pool.

```python
"""Run many sub-runs of threshold-mode chunks in one worker pool (see subchunk.py).

  batch.py ALPHA2_DIR BINARY T S SUBCACHE JOBS G6:j1,j2,... [G6:...]

For each listed (graph, chunk j) it runs the S sub-runs part[s::S] of the survey's
chunk reps[j::k] with the unchanged C `threshold T` mode, in the listed order, and
appends each result to SUBCACHE as soon as it finishes.  Sub-runs already in
SUBCACHE are skipped, so rerunning the same command resumes.
"""
import json
import sys
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from subchunk import decode_graph6  # noqa: E402


def main():
    alpha2, binary, t, s_count, subcache, jobs = sys.argv[1:7]
    t, s_count, jobs = int(t), int(s_count), int(jobs)
    sys.path.insert(0, alpha2)
    import s7_graphs as S7
    path = Path(subcache)
    done = set()
    if path.exists():
        for line in path.read_text().splitlines():
            done.add(json.loads(line)["key"])
    todo = []
    for spec in sys.argv[7:]:
        g6, chunks = spec.rsplit(":", 1)
        adj = decode_graph6(g6)
        assert S7.graph6(adj) == g6
        m = len(S7.edges(adj))
        reps = S7.pattern_orbits(adj)[0]
        k = min(S7.chunks_for(m), len(reps))
        for j in map(int, chunks.split(",")):
            part = reps[j::k]
            for s in range(s_count):
                key = f"{g6} {j}/{k} T{t} sub {s}/{s_count}"
                if key not in done:
                    todo.append((key, adj, part[s::s_count]))
    print(f"# batch start {time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime())} UTC:"
          f" {len(todo)} sub-runs to do, jobs={jobs}", flush=True)
    out = open(path, "a")

    def task(item):
        key, adj, sub = item
        return key, S7.run_chunk(binary, adj, sub, None, key, t)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = [pool.submit(task, item) for item in todo]
        for fut in as_completed(futures):
            key, result = fut.result()
            out.write(json.dumps({"key": key, "result": result}) + "\n")
            out.flush()
            assert result["above"] == "0", ("ABOVE THRESHOLD", key, result)
            print(time.strftime("%H:%M:%S", time.gmtime()), key,
                  "nodes", result["nodes"], "cpu", result["cpu"], flush=True)
    out.close()
    print("# batch done", flush=True)


if __name__ == "__main__":
    main()
```

### prefix_run.sh

One prefix line of `0 4` as its own C run (used with `xargs -P 6`).

```sh
#!/bin/bash
# Run one prefix line of JW??ww[O{w? (pattern I=0, e0=4) with the t-46df7e7f2a binary.
# usage: prefix_run.sh BIN CACHE "0 4 e1 [e2]"
# Appends "r=<r> line=<spec> | <C output>" to CACHE (skips if the spec is already cached).
set -u
BIN=$1; CACHE=$2; SPEC=$3
set -- $SPEC
R=$(( $# - 2 ))
if [ -f "$CACHE" ] && grep -qF "line=$SPEC |" "$CACHE"; then exit 0; fi
OUT=$(echo "$SPEC" | "$BIN" prefix 4096 $R 11 1028 516 3 1472 1472 1472 568 568 568 450 57) || { echo "FAIL $SPEC" >&2; exit 1; }
echo "r=$R line=$SPEC | $OUT" >> "$CACHE"
echo "$(date -u +%T) r=$R line=$SPEC | $OUT"
```

### prefix_combine.py

Checks the 50 prefix lines and derives the `sub 0/19` line (`--check` re-derives it from the jsonl).

```python
"""Part D: settle the one heavy pattern of `JW??ww[O{w?` chunk 2/32 (sub-run 0/19 = pattern line `0 4`)
from prefix-mode lines (s7_graphs.c `prefix 4096 r`, t-46df7e7f2a / S7prefix.md), and derive the
sub-run line `JW??ww[O{w? 2/32 T4096 sub 0/19` that the whole-pattern `threshold 4096` run would print.

Lines: `0 4 e1` (r = 1) for every e1 not in {4} u SPLIT, and `0 4 e1 e2` (r = 2) for e1 in SPLIT and every
e2 not in {4, e1}.  By S7prefix.md (Claim) these lines partition the (m-1)! tails of (I, e0) = (0, 4);
with above=0 in every line, no tail has B*2^n > 4096, i.e. B <= 2.  Node relation (S7prefix.md, applied
to this mixed r = 1 / r = 2 family; requires root not a stop, i.e. every line has nodes >= 2):
  the root is visited once per line (whole run: once)                  -> extra L - 1
  the depth-1 node e1 in SPLIT is visited by its (m-2) r=2 lines (whole: once) -> extra (m-3) each
  so nodes_whole = sum(nodes) - (L - 1) - |SPLIT| * (m - 3).
Every other node lies below exactly one line's prefix.  requests = 1, tails = (m-1)!, cpu = sum of cpu.

usage:
  prefix_combine.py ALPHA2_DIR PREFIX_CACHE.txt OUT_PREFIX.jsonl          (check, write prefix lines, print sub line)
  prefix_combine.py ALPHA2_DIR M19.jsonl --check SUB_LINE_JSON    (re-derive from the jsonl's prefix keys; compare)
"""
import json
import math
import sys

sys.path.insert(0, sys.argv[1])
import s7_graphs as s7  # noqa: E402  (main's driver, unchanged)

G6, J, K, T, S, SUB = "JW??ww[O{w?", 2, 32, 4096, 19, 0
ADJ_C = [1028, 516, 3, 1472, 1472, 1472, 568, 568, 568, 450, 57]  # the C command line's adjacency
SPLIT = (7, 16)
BASE = f"{G6} {J}/{K} T{T} sub {SUB}/{S}"


def decode(g6):
    n = ord(g6[0]) - 63
    bits = "".join(format(ord(ch) - 63, "06b") for ch in g6[1:])
    adj = [0] * n
    k = 0
    for j in range(n):
        for i in range(j):
            if bits[k] == "1":
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    assert s7.graph6(adj) == g6
    return adj


adj = decode(G6)
assert adj == ADJ_C, (adj, ADJ_C)
n, m = len(adj), len(s7.edges(adj))
reps = s7.pattern_orbits(adj)[0]
assert (n, m, s7.chunks_for(m)) == (11, 19, K)
part = reps[J::K]
assert len(part) == S and part[SUB::S] == [(0, 4)], part[SUB::S]
I0, E0 = part[SUB]

want = [(I0, E0, e1) for e1 in range(m) if e1 not in (E0, *SPLIT)]
want += [(I0, E0, e1, e2) for e1 in SPLIT for e2 in range(m) if e2 not in (E0, e1)]

if "--check" in sys.argv:
    lines = [r for r in map(json.loads, open(sys.argv[2])) if r["key"].startswith(BASE + " prefix ")]
    got = {tuple(int(v) for v in r["key"].split(" prefix ")[1].split()): r["result"] for r in lines}
    assert len(got) == len(lines)
else:
    got = {}
    for raw in open(sys.argv[2]):
        head, out = raw.rstrip("\n").split(" | ")
        spec = tuple(int(v) for v in head.split("line=")[1].split())
        res = dict(kv.split("=", 1) for kv in out.split())
        assert int(head.split()[0][2:]) == len(spec) - 2
        assert spec not in got or {**got[spec], "cpu": 0} == {**res, "cpu": 0}, spec
        got.setdefault(spec, res)

assert sorted(got) == sorted(want), (sorted(set(want) - set(got)), sorted(set(got) - set(want)))
tails = nodes = 0
cpu = 0.0
for spec in want:
    r = got[spec]
    rr = len(spec) - 2
    assert r["threshold"] == str(T) and r["above"] == "0" and r["denom"] == str(1 << n), spec
    assert r["requests"] == "1" and int(r["tails"]) == math.factorial(m - 1 - rr), spec
    assert int(r["nodes"]) >= 2, spec  # root is not a stop
    tails += int(r["tails"])
    nodes += int(r["nodes"])
    cpu += float(r["cpu"])
assert tails == math.factorial(m - 1)
whole = nodes - (len(want) - 1) - len(SPLIT) * (m - 3)
sub = {"key": BASE, "result": {"requests": "1", "tails": str(tails), "nodes": str(whole),
                               "threshold": str(T), "above": "0", "denom": str(1 << n),
                               "cpu": "%.6f" % cpu},
       "via": f"{len(want)} prefix-mode lines (S7prefix.md): r=1 for e1 not in {{4,7,16}}, r=2 for e1 in {{7,16}}"}

if "--check" in sys.argv:
    given = json.loads(sys.argv[sys.argv.index("--check") + 1])
    assert given["key"] == sub["key"] and given["result"] == sub["result"], (given, sub)
    print(f"prefix check OK: {len(want)} lines, tails {tails} = 18!, nodes {whole:,} "
          f"(sum {nodes:,} - {len(want) - 1} - {len(SPLIT)}x{m - 3}), cpu {cpu:,.1f}")
else:
    with open(sys.argv[3], "w") as out:
        for spec in want:
            out.write(json.dumps({"key": f"{BASE} prefix {' '.join(map(str, spec))}",
                                  "result": got[spec]}) + "\n")
    print(json.dumps(sub))
```

### prefix_mixed_test.py

The mixed r=1/r=2 node relation against whole runs on a light pattern.

```python
"""Check prefix_combine.py's mixed r=1 / r=2 node relation on light patterns of JW??ww[O{w? (n=11, m=19).

For a pattern (I, e0) and a set SPLIT of e1 values: run the whole pattern (`threshold 4096`), the r=1
lines for e1 not in {e0} u SPLIT and the r=2 lines for e1 in SPLIT; check all above=0, tails sum to 18!,
and nodes_whole = sum(nodes) - (L - 1) - |SPLIT| * (m - 3).

usage: python3 -I prefix_mixed_test.py BINARY "I e0 s1 s2 ..." ["I e0 s1 ..." ...]
"""
import math
import subprocess
import sys

ADJ = "1028 516 3 1472 1472 1472 568 568 568 450 57".split()
M = 19


def run(mode, line):
    args = [sys.argv[1]] + mode + ["11"] + ADJ
    out = subprocess.run(args, input=line + "\n", capture_output=True, text=True, check=True).stdout
    return dict(kv.split("=", 1) for kv in out.split())


bad = 0
for case in sys.argv[2:]:
    I, e0, *split = map(int, case.split())
    whole = run(["threshold", "4096"], f"{I} {e0}")
    lines = [f"{I} {e0} {e1}" for e1 in range(M) if e1 not in (e0, *split)]
    lines += [f"{I} {e0} {e1} {e2}" for e1 in split for e2 in range(M) if e2 not in (e0, e1)]
    res = [run(["prefix", "4096", str(len(x.split()) - 2)], x) for x in lines]
    assert all(r["above"] == "0" for r in res) and whole["above"] == "0"
    tails = sum(int(r["tails"]) for r in res)
    s = sum(int(r["nodes"]) for r in res)
    derived = s - (len(lines) - 1) - len(split) * (M - 3)
    ok = tails == math.factorial(M - 1) == int(whole["tails"]) and derived == int(whole["nodes"])
    ok &= all(int(r["nodes"]) >= 2 for r in res)
    bad += not ok
    print(f"pattern ({I},{e0}) split {split}: {len(lines)} lines, tails {tails}, sum nodes {s:,}, "
          f"derived {derived:,}, whole {int(whole['nodes']):,}: {'OK' if ok else 'MISMATCH'}")
print("mixed relation:", "OK" if not bad else "FAILED")
sys.exit(1 if bad else 0)
```

### build_m19.py

Sub-run cache + prefix lines -> logs/s7_graphs11_m19.jsonl.

```python
"""Build logs/s7_graphs11_m19.jsonl from the sub-run cache.

For each of the 2 graphs and each chunk j/32, take the sub-run size S whose S sub-runs
`<g6> j/32 T4096 sub s/S` are all present (S = 8 preferred), and write
  1. those sub-run lines, in sub-cache order (a key that repeats keeps its first line; a repeat
     must agree on every field but cpu), then
  1b. the prefix-mode lines of PREFIX.jsonl, if given (keys `<sub-run key> prefix I e0 e1 [e2]`), then
  2. one chunk line `<g6> j/32 T4096` per chunk: requests, tails and nodes are the sums over the
     sub-runs, cpu is the sum of their cpu (see check_m19.py for why the sums are the whole-run values).
Chunks without a complete S are listed as missing and get no line.

usage: python3 -I build_m19.py SUBCACHE.jsonl OUT.jsonl [PREFIX.jsonl]
"""
import json
import sys

GRAPHS = ["Jk???{]J`[?", "JW??ww[O{w?"]
K, T = 32, 4096

lines, cache = [], {}
for line in open(sys.argv[1]):
    r = json.loads(line)
    key = r["key"]
    if key in cache:
        assert {**cache[key], "cpu": 0} == {**r["result"], "cpu": 0}, key
        continue
    cache[key] = r["result"]
    lines.append(r)

used, chunk_lines, missing = set(), [], []
for g6 in GRAPHS:
    for j in range(K):
        base = f"{g6} {j}/{K} T{T}"
        choice = None
        for S in (8, 19):
            keys = [f"{base} sub {s}/{S}" for s in range(S)]
            if all(k in cache for k in keys):
                choice = keys
                break
        if choice is None:
            missing.append(f"{g6} {j}")
            continue
        subs = [cache[k] for k in choice]
        assert all(r["threshold"] == str(T) and r["above"] == "0" for r in subs), base
        used.update(choice)
        total = {
            "requests": str(sum(int(r["requests"]) for r in subs)),
            "tails": str(sum(int(r["tails"]) for r in subs)),
            "nodes": str(sum(int(r["nodes"]) for r in subs)),
            "threshold": str(T), "above": "0", "denom": subs[0]["denom"],
            "cpu": "%.6f" % sum(float(r["cpu"]) for r in subs),
        }
        chunk_lines.append({"key": base, "result": total})

with open(sys.argv[2], "w") as out:
    for r in lines:
        if r["key"] in used:
            out.write(json.dumps(r) + "\n")
    if len(sys.argv) > 3:  # prefix-mode lines behind a derived sub-run line (prefix_combine.py)
        for line in open(sys.argv[3]):
            r = json.loads(line)
            assert " prefix " in r["key"] and r["key"].split(" prefix ")[0] in used, r["key"]
            out.write(json.dumps(r) + "\n")
    for r in chunk_lines:
        out.write(json.dumps(r) + "\n")
print(f"{len(used)} sub-run lines, {len(chunk_lines)} chunk lines; missing {len(missing)}: {missing}")
```

### check_m19.py

The sub-run check (prints `m19 check: OK`).

```python
"""Part D check: every chunk line `<g6> j/32 T4096` of the two m = 19 graphs equals the sum of its
sub-run lines `<g6> j/32 T4096 sub s/S` (S = 8, or 19 for one chunk), and the sub-runs partition the
chunk's pattern list reps[j::32] as part[s::S].  Every run is the unchanged C `threshold 4096` mode and
reports above=0, so each chunk's largest off-top split average is at most 2 (S7threshold.md, Claim).

Why the sums are the whole-chunk values: with above=0 the incumbent best_scaled stays at T = 4096 for
the whole run, and the C search of a pattern (visit) depends only on (pattern, best_scaled).  So a
chunk run is the concatenation of its patterns' searches, and requests, tails and nodes add up over
any partition of its pattern list; only cpu differs.

#2 chunk 2's sub-run 0/19 is the single pattern `0 4`; it was run as 50 prefix-mode lines
(S7prefix.md), and with --prefix its sub-run line is re-derived from them by prefix_combine.py --check.

usage: python3 -I check_m19.py ALPHA2_DIR CACHE.jsonl [CACHE2.jsonl ...] [--prefix M19.jsonl]
"""
import json
import math
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, sys.argv[1])
import s7_graphs as s7  # noqa: E402  (main's driver, unchanged)

GRAPHS = ["Jk???{]J`[?", "JW??ww[O{w?"]
T = 4096


def decode(g6):
    n = ord(g6[0]) - 63
    bits = "".join(format(ord(ch) - 63, "06b") for ch in g6[1:])
    adj = [0] * n
    k = 0
    for j in range(n):
        for i in range(j):
            if bits[k] == "1":
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    assert s7.graph6(adj) == g6
    return adj


args = sys.argv[2:]
prefix = None
if "--prefix" in args:
    i = args.index("--prefix")
    prefix = args[i + 1]
    del args[i:i + 2]
cache = {}
for path in args:
    for line in open(path):
        r = json.loads(line)
        if " prefix " in r["key"]:
            continue  # prefix-mode lines of #2 2/32 sub 0/19: checked via --prefix below
        assert r["key"] not in cache or {**cache[r["key"]], "cpu": 0} == {**r["result"], "cpu": 0}, r["key"]
        cache.setdefault(r["key"], r["result"])

FIELDS = ("requests", "tails", "nodes")
bad = 0
total_cpu = 0.0
for g6 in GRAPHS:
    adj = decode(g6)
    n, m = len(adj), len(s7.edges(adj))
    reps, aut, edge_action = s7.pattern_orbits(adj)
    k = s7.chunks_for(m)
    assert (n, m, k) == (11, 19, 32), (n, m, k)
    nodes = cpu = subs_used = 0
    req = tails = 0
    splits = {}
    for j in range(k):
        key = f"{g6} {j}/{k} T{T}"
        part = reps[j::k]
        if key not in cache:
            print(f"{g6}: chunk {j} MISSING")
            bad += 1
            continue
        whole = cache[key]
        sub_s = sorted({int(x.split()[-1].split("/")[1]) for x in cache
                        if x.startswith(key + " sub ")})
        ok = True
        if len(sub_s) != 1:
            print(f"{g6}: chunk {j}: sub-run sizes {sub_s} (want exactly one S)")
            ok = False
        else:
            S = sub_s[0]
            splits[S] = splits.get(S, 0) + 1
            subs = [cache.get(f"{key} sub {s}/{S}") for s in range(S)]
            if None in subs:
                print(f"{g6}: chunk {j}: missing sub-runs {[s for s, r in enumerate(subs) if r is None]}/{S}")
                ok = False
            else:
                for s, r in enumerate(subs):
                    ok &= r["threshold"] == str(T) and r["above"] == "0" and r["denom"] == str(1 << n)
                    ok &= int(r["requests"]) == len(part[s::S])
                    ok &= int(r["tails"]) == len(part[s::S]) * math.factorial(m - 1)
                for f in FIELDS:
                    ok &= int(whole[f]) == sum(int(r[f]) for r in subs)
                ok &= abs(float(whole["cpu"]) - sum(float(r["cpu"]) for r in subs)) < 1e-5
                subs_used += S
        ok &= whole["threshold"] == str(T) and whole["above"] == "0" and whole["denom"] == str(1 << n)
        ok &= int(whole["requests"]) == len(part)
        if not ok:
            print(f"{g6}: chunk {j}: FAILED")
            bad += 1
        req += int(whole["requests"])
        tails += int(whole["tails"])
        nodes += int(whole["nodes"])
        cpu += float(whole["cpu"])
    cover = req == len(reps) and tails == len(reps) * math.factorial(m - 1)
    bad += not cover
    total_cpu += cpu
    print(f"{g6}: n={n} m={m} aut={aut} edge_order_orbits={math.factorial(m) // edge_action} "
          f"pattern_orbits={len(reps)}; chunks {k} as {subs_used} sub-runs (S: {splits}); "
          f"requests {req} tails {tails} (= patterns x {m - 1}!: {cover}); prefix nodes {nodes:,}; "
          f"cpu {cpu:,.1f}; all runs above=0 at T={T}/2048, so max B <= 2")
PKEY = "JW??ww[O{w? 2/32 T4096 sub 0/19"
if prefix:
    combine = Path(__file__).resolve().parent / "prefix_combine.py"
    line = json.dumps({"key": PKEY, "result": cache[PKEY]})
    rc = subprocess.run([sys.executable, "-I", str(combine), sys.argv[1], prefix, "--check", line]).returncode
    bad += rc != 0
else:
    print("prefix lines not checked (no --prefix)")
    bad += PKEY in cache
print(f"total cpu {total_cpu:,.1f}")
print("m19 check:", "OK" if not bad else "FAILED")
sys.exit(1 if bad else 0)
```
