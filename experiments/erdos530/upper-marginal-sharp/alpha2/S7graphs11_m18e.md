# S7 on eleven vertices, $m=18$, part E: 2 graphs

This is part E of 3 of the $m=18$ follow-up to [S7graphs11.md](S7graphs11.md) (task t-569d827543). It covers two of the six eleven-vertex graphs with odd girth at least seven and 18 edges, numbered as in [S7graphs11.md § Not finished](S7graphs11.md): #1 `J_QO__fIpU?` and #6 `JW?GOkUQ[k?`.

The runs are of three kinds. Nine of #1's 16 runs use the exact mode of [S7graphs11.md](S7graphs11.md). The other runs use **threshold mode** ([S7threshold.md](S7threshold.md), accepted with t-148f33b9d5): #1's chunks 2 and 10 and all 16 runs of #6 at $T=4095/2048$, one scaled unit below 2, and #1's chunks 9, 12, 13, 14 and 15 at $T=2$ (`--threshold 2`, scaled 4096), as parts F and G do. The task's creator approved this in its thread (swarm messages 46046, 46224 and 46381) and said how the criteria read under it. Exact mode had run #1's chunk 2 past 45 minutes of wall time twice without finishing. At $T=4095/2048$ it took 104.3 CPU-s.
- At $T=4095/2048$, a run reports `above=1` exactly when the chunk's largest off-top split average is at least 2. It then returns that exact maximum and a witness order, which the driver re-evaluates. It reports `above=0` when the chunk's maximum is below 2 (S7threshold.md, Claim).
- At $T=2$, a run reports `above=0` exactly when the chunk's largest off-top split average is at most 2. With `above=1` it would return the exact maximum, above 2, with a witness, and the exact $|K|$ follow-up would apply. Both threshold modes seed the incumbent at $T$, so a $T=4095/2048$ run already prunes every prefix whose bound is at most $4095/2048$ from the start. A prefix's scaled bound $U(P)\cdot2^{11}$ is an integer, because the number of splits divides $2^{11}$ (`s7_graphs.c`, `total * (size / pair_count)`). So the only extra prefixes a $T=4095/2048$ run keeps are those whose bound is exactly 2, until it has found a witness at 2; a $T=2$ run prunes these too. The $T=2$ runs give no witness, so they are not used to claim the exact maximum.

**[Exact computation]** For both graphs, all 16 chunks are covered, and the largest split average of the bound $B$ of [S7graphs.md](S7graphs.md) is **2**.
- #1: [exact computation: 9 exact + 2 T4095 + 5 T4096 threshold runs, S7threshold.md Claim]. Its max $B$ is 2 because the exact runs and both $T=4095/2048$ runs reach 2 with verified witnesses. Its 5 runs at $T=2$ all report `above=0`, so none of those chunks exceeds 2.
- #6: [exact computation via threshold mode, T=4095, S7threshold.md Claim]. All 16 runs report `above=1` with scaled value 4096, so every chunk's maximum is exactly 2, and the driver re-evaluated each witness.

The part took **12,934.8 CPU-s**. Of that, 12,261.6 CPU-s are the 31 new runs. The other 673.3 CPU-s are the exact chunk-0 run of #1, already in the committed cache. All CPU figures are rounded sums of the unrounded per-run values, so 12,261.6 + 673.3 shows as 12,934.8.

**[Proved from the computation, via S7graphs.md]** So Conjecture S7 holds for these 2 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for both. It holds at every retention vector and for randomized maximum-cardinality rules. No run found $B>2$, so no exact $|K|$ follow-up is needed.

**Not claimed here:** the other four graphs with $m=18$ (part F, t-40e24215ba, and part G, t-ea1cb1be1a, both accepted) and the two graphs with $m=19$. Parts F and G were both accepted before this part was submitted (G at swarm entry 46486). So, as the task asks, this commit also updates [S7graphs11.md](S7graphs11.md) (a new $m=18$ paragraph for all six graphs, with the CPU of each part, and the $m=18$ entries of § Not finished, now headed $m=19$) and ROADMAP.md's eleven-vertex sentence. With the $m=17$ parts A, B and C, that gives 1092 of the 1094 graphs.

## Results [exact computation]

Per graph, from the four passes and the union check at the end of the survey section of [logs/s7_graphs11_m18e.log](logs/s7_graphs11_m18e.log). #1 has no single survey row, because no single command covers a mix of exact and threshold runs. So #1 prints as three `PARTIAL` lines (9/16 exact runs, 2/16 runs at $T=4095/2048$, 5/16 runs at $T=2$) and #6 as one threshold row. The union check (below) adds them up.

| # | graph6 | aut | edge-order orbits | pattern orbits | runs | prefix nodes | max $B$ | CPU-s | status |
|:--|:--|--:|--:|--:|--:|--:|--:|--:|:--|
| #1 | `J_QO__fIpU?` | 4 | 1,600,593,426,432,000 | 3,776 | 9 exact + 2 T4095 + 5 T4096 | 10,666,642,545 | 2 | 9,061.3 | [exact computation: 9 exact + 2 T4095 + 5 T4096 threshold runs, S7threshold.md Claim] |
| #6 | `JW?GOkUQ[k?` | 8 | 800,296,713,216,000 | 1,904 | 16 threshold | 6,207,038,459 | 2 | 3,873.5 | [exact computation via threshold mode, T=4095, S7threshold.md Claim] |
| **total** | **2 graphs** | | **2,400,890,139,648,000** | **5,680** | **32** | **16,873,681,004** | **2** | **12,934.8** | |

"Runs" counts the $2^{18-14}=16$ runs per graph. "Prefix nodes" and "CPU-s" are sums over the 16 runs used per graph. CPU was measured on a shared 4-core host at load 7–19, so it is a measurement only. It counts only finished runs. Runs cut off by a turn's timeout, the exact runs of #1 that were stopped when the plan switched to threshold mode, and the stopped runs named in § Method, are not counted. Every exact run and every run at $T=4095/2048$ reports a witness at $B=2$. The union check re-evaluates all 27 of them: 11 of #1 and 16 of #6. The survey's #6 row prints one witness, $I=12$, sum 1024 over 512 splits.

**Per chunk** (crit 1 as amended in 46381): the run used for each chunk, with its mode (T4095 = $T=4095/2048$, T4096 = $T=2$), `above`, scaled value $B\cdot2^{11}$, prefix nodes and CPU-s, read from [logs/s7_graphs11_m18e.jsonl](logs/s7_graphs11_m18e.jsonl) and, for #1's chunk 0, [logs/s7_graphs11.jsonl](logs/s7_graphs11.jsonl).
#1 `J_QO__fIpU?`

| chunk | mode | above | scaled ($B\cdot2048$) | $B$ | prefix nodes | CPU-s |
|--:|:--|:-:|--:|--:|--:|--:|
| 0 | exact | – | 4096 | 2 | 1,099,223,819 | 673.3 |
| 1 | exact | – | 4096 | 2 | 345,429,401 | 249.7 |
| 2 | threshold T4095 | 1 | 4096 | 2 | 277,653,801 | 104.3 |
| 3 | exact | – | 4096 | 2 | 1,171,922,894 | 1,179.1 |
| 4 | exact | – | 4096 | 2 | 955,222,998 | 626.6 |
| 5 | exact | – | 4096 | 2 | 771,793,014 | 763.1 |
| 6 | exact | – | 4096 | 2 | 704,636,978 | 1,109.9 |
| 7 | exact | – | 4096 | 2 | 759,419,770 | 743.6 |
| 8 | exact | – | 4096 | 2 | 518,074,073 | 473.1 |
| 9 | threshold T4096 | 0 | – | ≤ 2 | 834,272,947 | 770.0 |
| 10 | threshold T4095 | 1 | 4096 | 2 | 617,361,306 | 613.0 |
| 11 | exact | – | 4096 | 2 | 949,086,154 | 858.6 |
| 12 | threshold T4096 | 0 | – | ≤ 2 | 375,497,620 | 313.9 |
| 13 | threshold T4096 | 0 | – | ≤ 2 | 459,948,344 | 291.6 |
| 14 | threshold T4096 | 0 | – | ≤ 2 | 455,792,354 | 144.9 |
| 15 | threshold T4096 | 0 | – | ≤ 2 | 371,307,072 | 146.7 |
| **all 16** | | | | | **10,666,642,545** | **9,061.3** |

#6 `JW?GOkUQ[k?`

| chunk | mode | above | scaled ($B\cdot2048$) | $B$ | prefix nodes | CPU-s |
|--:|:--|:-:|--:|--:|--:|--:|
| 0 | threshold T4095 | 1 | 4096 | 2 | 265,049,190 | 137.7 |
| 1 | threshold T4095 | 1 | 4096 | 2 | 320,751,610 | 140.5 |
| 2 | threshold T4095 | 1 | 4096 | 2 | 386,302,741 | 155.8 |
| 3 | threshold T4095 | 1 | 4096 | 2 | 210,629,515 | 102.1 |
| 4 | threshold T4095 | 1 | 4096 | 2 | 729,150,963 | 752.2 |
| 5 | threshold T4095 | 1 | 4096 | 2 | 335,350,116 | 276.2 |
| 6 | threshold T4095 | 1 | 4096 | 2 | 321,600,322 | 259.3 |
| 7 | threshold T4095 | 1 | 4096 | 2 | 286,554,372 | 80.2 |
| 8 | threshold T4095 | 1 | 4096 | 2 | 313,924,292 | 173.4 |
| 9 | threshold T4095 | 1 | 4096 | 2 | 222,134,278 | 82.0 |
| 10 | threshold T4095 | 1 | 4096 | 2 | 1,151,414,889 | 890.4 |
| 11 | threshold T4095 | 1 | 4096 | 2 | 358,406,111 | 233.7 |
| 12 | threshold T4095 | 1 | 4096 | 2 | 335,256,639 | 245.4 |
| 13 | threshold T4095 | 1 | 4096 | 2 | 259,786,900 | 119.1 |
| 14 | threshold T4095 | 1 | 4096 | 2 | 464,570,582 | 144.2 |
| 15 | threshold T4095 | 1 | 4096 | 2 | 246,155,939 | 81.4 |
| **all 16** | | | | | **6,207,038,459** | **3,873.5** |

**Cost [measurement].** #1's exact runs took 249.7–1,179.1 CPU-s each, 6,676.9 in all. Its $T=4095/2048$ runs took 104.3 (chunk 2) and 613.0 (chunk 10), and its $T=2$ runs 144.9–770.0, 1,667.1 in all. #6's runs took 80.2–890.4 CPU-s each. #1 took 9,061.3 CPU-s in total. S7graphs11.md projected 10,772 from chunk 0, so the actual cost was 0.84 times the projection. #6 had no projection.

## Method

The method, the binary and the driver are those of [S7graphs11.md](S7graphs11.md) and [S7threshold.md](S7threshold.md), unchanged: `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty. The binary was built with `cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c`, without `NDEBUG`, so the per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active in both modes. The survey also asserts tails = representatives × $(m-1)!$ per run, and per graph for a complete row.

**Commands.** These are [S7graphs11.md § Resume](S7graphs11.md) with the 2 ids and `--max-m 18`, split by mode and threshold. The cache began as a copy of the committed [logs/s7_graphs11.jsonl](logs/s7_graphs11.jsonl), which holds #1's exact chunk 0. Over five turns (2026-12-16 03:42 to 07:34) each command ran under a timeout and resumed from the cache.

```sh
cp logs/s7_graphs11.jsonl $TMPDIR/cache11.jsonl
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
S="python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 18 --cache $TMPDIR/cache11.jsonl"
$S --graphs 'J_QO__fIpU?' --chunks 0 1 3 4 5 6 7 8 11 --jobs 4                          # exact
$S --graphs 'J_QO__fIpU?' --chunks 2 10 --threshold 4095/2048 --jobs 2                 # threshold T4095
$S --graphs 'J_QO__fIpU?' --chunks 9 12 13 14 15 --threshold 2 --jobs 3                 # threshold T4096
$S --graphs 'JW?GOkUQ[k?' --threshold 4095/2048 --jobs 4                               # threshold T4095
```

The exact runs came from the plain § Resume command with both ids, until the switch. Its `--chunks` list then left out chunk 2, which never finished in exact mode. Two commands could run at once because some threshold runs used copies of the cache: #1's chunk 10 at $T=4095/2048$ and its 5 runs at $T=2$ on one copy, #6's chunks 14 and 15 on another. Their new lines were then appended to the working cache by key, in each copy's order (no key was in two caches). A first attempt at #1's chunks 9 and 12–15 at $T=4095/2048$ was stopped after 3 minutes, when the creator allowed $T=2$ (46381). It cached nothing. Only finished runs enter the cache. [logs/s7_graphs11_m18e.jsonl](logs/s7_graphs11_m18e.jsonl) is the set of cache lines whose key is not in `logs/s7_graphs11.jsonl`, in cache order. It has 31 lines: 8 exact keys of #1, 18 keys ending in ` T4095` (2 of #1, 16 of #6) and 5 keys of #1 ending in ` T4096`. Every key belongs to one of the 2 graphs, and no key repeats. [logs/s7_graphs11_m18e.log](logs/s7_graphs11_m18e.log) is a final pass of the four commands above over the full cache, which started no run. The union check and the fresh check follow it.

## Checks [computation]

- **Union check** (output in the log, source in [§ Union check script](#union-check-script)): a short script imports `s7_graphs.py` and, per graph, takes the 16 keys the plan uses: for #1, `J_QO__fIpU? c/16` for c ∈ {0, 1, 3, 4, 5, 6, 7, 8, 11}, `J_QO__fIpU? c/16 T4095` for c ∈ {2, 10} and `J_QO__fIpU? c/16 T4096` for c ∈ {9, 12, 13, 14, 15}; for #6, `JW?GOkUQ[k? c/16 T4095` for all 16. It checks that requests add up to the graph's pattern orbits and tails to patterns × 17!. It re-evaluates every witness the runs report with `check_witness`, not just the best one. It prints `union check: OK`. Both graphs have all 16 chunks once each, with requests 3,776 and 1,904 and tails equal to patterns × 17!. All 27 witnesses are at $B=2$, and #1's five $T=2$ runs report `above=0`.
- **Replay:** with `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m18e.jsonl` as the cache, the four commands print the same lines as the log apart from CPU, without starting a run. The cache file has 1,605 lines before and after and is byte-identical (`cmp`). The union check on it also prints the same lines.
- **Fresh check:** two runs, one per graph, were rerun with an empty cache. They are #1's exact `J_QO__fIpU? 1/16` (`--chunks 1`) and #6's threshold run `JW?GOkUQ[k? 7/16 T4095` (`--chunks 7 --threshold 4095/2048`), each with `--jobs 1 --cache <empty file>`. Every result field except `cpu` equals the cached one: for #1's chunk 1, 234.8 CPU-s fresh against 249.7 cached; for #6's chunk 7, 80.4 against 80.2. The commands, their output and the field-by-field comparison are at the end of the log.
- **Files:** `git diff origin/main -- s7_graphs.c s7_graphs.py` is empty, and the only existing files changed are S7graphs11.md and ROADMAP.md, under the task's exception (parts F and G accepted).
- `scripts/check.sh --changed` passes (no Lean module changed).

## Union check script

Run from `alpha2/` as `python3 -I check_union.py . CACHE`, with CACHE = `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m18e.jsonl`. It imports the unchanged `s7_graphs.py` and only reads the cache.

```python
"""Part E union check: per graph, the runs it uses (exact keys for some chunks, T4095 keys for the rest)
cover chunks 0..15 once; requests and tails add up to the graph's patterns and patterns x (m-1)!;
every reported witness (exact runs and threshold runs with above=1) is re-evaluated with
s7_graphs.check_witness; the graph's max B is the largest verified value (and 2 when none exceeds it).

usage: python3 -I check_union.py ALPHA2_DIR CACHE.jsonl
"""
import json, math, sys
from fractions import Fraction

sys.path.insert(0, sys.argv[1])
import s7_graphs as s7  # noqa: E402  (main's driver, unchanged)

T = 4095
PLAN = {  # graph6 -> {chunk: "exact" | "T4095" | "T4096"}  (T4096 per amber-ibis 46381)
    "J_QO__fIpU?": {**{c: "exact" for c in (0, 1, 3, 4, 5, 6, 7, 8, 11)},
                    **{c: "T4095" for c in (2, 10)},
                    **{c: "T4096" for c in (9, 12, 13, 14, 15)}},
    "JW?GOkUQ[k?": {c: "T4095" for c in range(16)},
}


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


cache = {}
for line in open(sys.argv[2]):
    r = json.loads(line)
    cache[r["key"]] = r["result"]

bad = 0
for g6, plan in PLAN.items():
    adj = decode(g6)
    n, m = len(adj), len(s7.edges(adj))
    reps, aut, edge_action = s7.pattern_orbits(adj)
    assert sorted(plan) == list(range(16)) and s7.chunks_for(m) == 16
    used, missing = [], []
    for c, kind in sorted(plan.items()):
        key = f"{g6} {c}/16" + ("" if kind == "exact" else f" {kind}")
        if key not in cache:
            missing.append(c)
            continue
        used.append((c, kind, key, cache[key]))
    req = sum(int(r["requests"]) for *_, r in used)
    tails = sum(int(r["tails"]) for *_, r in used)
    nodes = sum(int(r["nodes"]) for *_, r in used)
    cpu = sum(float(r["cpu"]) for *_, r in used)
    ok_cover = req == len(reps) and tails == len(reps) * math.factorial(m - 1)
    values, below = [], []
    for c, kind, key, r in used:
        if kind != "exact":
            t = int(kind[1:])
            assert r["threshold"] == str(t) and r["denom"] == str(1 << n)
            if r["above"] == "0":
                below.append(f"{c}@{kind}")
                continue
        value, i, order, total = s7.check_witness(adj, n, r)
        if kind != "exact":
            assert value > Fraction(t, 1 << n)
        values.append((value, c, kind))
    best = max([v for v, _, _ in values] + [Fraction(2)])
    n_exact = sum(k == "exact" for _, k, _, _ in used)
    kinds = {k: sum(kk == k for _, kk, _, _ in used) for k in sorted(set(plan.values()))}
    if missing:
        print(f"{g6}: MISSING chunks {missing}")
    print(f"{g6}: n={n} m={m} aut={aut} edge_order_orbits={math.factorial(m) // edge_action} pattern_orbits={len(reps)}; runs used {len(used)}/16 "
          f"({kinds}); requests {req} tails {tails} "
          f"(= patterns x {m - 1}!: {ok_cover}); prefix nodes {nodes:,}; cpu {cpu:,.1f}")
    print(f"  witnesses re-evaluated: {len(values)} (all B = {sorted(set(str(v) for v, _, _ in values))}); "
          f"threshold runs with above=0 (T4095: chunk max < 2; T4096: chunk max <= 2): {below or 'none'}; max B = {best}")
    bad += bool(missing) or not ok_cover or best != 2
print("union check:", "OK" if not bad else "FAILED")
sys.exit(1 if bad else 0)
```
