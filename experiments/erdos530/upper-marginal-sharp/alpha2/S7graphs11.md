# S7 on the graphs of odd girth at least seven with eleven vertices

**[Exact computation]** Take each of the **1062** non-bipartite graphs on eleven vertices with odd girth at least seven and at most **16** edges, disconnected ones included. On every one of them, the largest split average of the bound $B$ of [S7graphs.md](S7graphs.md) is **2**. The survey took $\approx2.6\cdot10^4$ CPU-s. Every graph has an off-top witness that attains 2, with $I$ disjoint from the first edge, and the log prints it. No graph has max $B>2$, so the exact $|K|$ follow-up was never needed. See the [survey log](logs/s7_graphs11.log).

**[Proved from the computation]** So Conjecture S7 holds for these 1062 graphs $H$ and every edge-first priority rule. By [S7graphs.md, "Rank inequality at arbitrary retentions"](S7graphs.md), the rank inequality $x(V)\le2$ holds on $\bar H$ for each of these $H$. It holds at every retention vector and for randomized maximum-cardinality rules.

**$m=17$ [exact computation; proved from the computation].** All 24 graphs with 17 edges were finished later in three parts (A, B, C), and each has max $B=2$. So S7 and $x(V)\le2$ on $\bar H$ hold for all **1086** graphs with $m\le17$. See [§ $m=17$](#m17-all-24-graphs-exact-computation).

**$m=18$, parts E, F and G [exact computation, mostly in threshold mode; proved from the computation].** All six graphs with 18 edges have max $B=2$: #1 `J_QO__fIpU?` and #6 `JW?GOkUQ[k?` in part E ([S7graphs11_m18e.md](S7graphs11_m18e.md), t-569d827543), #2 `J?A^?oWWZB?` and #5 `JW??A?^Fs{?` in part F ([S7graphs11_m18f.md](S7graphs11_m18f.md), t-40e24215ba), and #3 `` J_??AMwN`{? `` and #4 `JWOGOkUDcB_` in part G ([S7graphs11_m18g.md](S7graphs11_m18g.md), t-ea1cb1be1a). The threshold runs are read through [S7threshold.md](S7threshold.md)'s Claim. So S7, and $x(V)\le2$ on $\bar H$, hold for these 6 graphs too. They took 20,600.1 CPU-s: E 12,934.8, F 2,108.1, G 5,557.2. So 1092 of the 1094 graphs are done: the 1062 of § Results, the 24 with $m=17$ (parts A, B, C), and the 6 with $m=18$ (parts E, F, G).

**Not claimed:** the 2 graphs with $m=19$ edges, #1 `` Jk???{]J`[? `` and #2 `JW??ww[O{w?`. The sampled chunk-0 runs in [§ Not finished](#not-finished-m19-measured-cost-computation) are measurements only. The scope of t-514d94e99e was narrowed from $m\le17$ to $m\le16$ by the task's creator, in its thread (swarm message 43358), after the measured cost per edge (§ Results) put $m=17$ at about 8–10 turns on this host. The chunk measurements made after that put $m=17$ at roughly $5\cdot10^4$ CPU-s; it took $4.3\cdot10^4$.

## Method [proved: S7graphs.md]

The method is unchanged. The bound $B$, the first-edge reduction, the prefix bound and the orbit reduction are those of [S7graphs.md](S7graphs.md). The per-pattern assertion that the covered subtrees add up to $(m-1)!$ is active: `s7_graphs.c` refuses to compile with `NDEBUG`, and `python3 -O s7_graphs.py` refuses to run. Graphs with $m>14$ are split into $2^{m-14}$ runs, and the cache keys are those of [S7graphs10.md](S7graphs10.md), so the committed partial cache resumed unchanged. That cache was `logs/s7_graphs11_partial.jsonl` (316 lines); its lines are the first 316 lines of `logs/s7_graphs11.jsonl`.

**Binary.** Every cached run with $m\le16$ was made with `s7_graphs.c` as committed by S7graphs10.md. Later, in 830795d1 (t-91ef7d9731), main changed that file: MAX_N went to 14, the one-side table became the on-demand `one_side_bound`, and a `scores` mode was added. Two checks show the change does not affect these results:
- `run_s7_11.sh` builds the current file and reruns 10 random graphs from scratch with it (§ Checks). It asserts that every run is identical to the cached one apart from CPU.
- One $m=16$ run (`J@?GbHCakT? 1/4`), rerun with the current binary, gave identical fields (cpu 113 s vs 105 s).

The $m\ge17$ measurement runs were made with the current binary.

Driver changes in `s7_graphs.py`. None of them touches a bound or a row.
- `--max-m M` surveys only the graphs with at most $M$ edges. For the rest it prints a `NOT RUN` count and one line per graph: the graph's number within its edge count (survey order), its graph6, the runs already in the cache, their CPU, a projected per-graph CPU, and the largest $B$ so far.
- Pending runs start in order of edge count, cheapest first, so that whole edge counts finish early.
- The survey prints totals by $(n,m)$ for $n\ge10$.
- `--recheck K --seed S` reruns $K$ complete graphs of the largest $n$ without the cache. They are drawn with `random.Random(S)`. It asserts that every run's output equals the cached one apart from the CPU field.
- `--graphs G6 …` restricts the survey to the listed graphs. This is for follow-ups that split the remaining graphs.
- `--chunks J …` starts only the runs with chunk index $j\in J$, for cost measurement. A graph with missing runs prints as `PARTIAL`, with its runs, CPU, projection and largest $B$ so far. It gets no row, and nothing is claimed for it.

## Results by edge count, $n = 11$ [exact computation for $m\le16$]

These are the survey's totals for $n=11$, from [logs/s7_graphs11.log](logs/s7_graphs11.log). "Edge-order orbits" is $m!$ divided by the order of the automorphism group acting on the edges, summed over graphs. "Pattern orbits" counts the (I, top edge) representatives. CPU is measured on a shared 4-core host at load 12–26.

| $m$ | graphs | C runs | edge-order orbits | pattern orbits | prefix nodes | max $B$ | CPU-s |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 1 | 360 | 100 | 1,253 | 2 | 0.0 |
| 8 | 2 | 2 | 23,040 | 1,306 | 18,301 | 2 | 0.1 |
| 9 | 10 | 10 | 1,134,720 | 11,698 | 232,030 | 2 | 0.5 |
| 10 | 31 | 31 | 52,387,200 | 76,386 | 2,286,363 | 2 | 3.8 |
| 11 | 106 | 106 | 2,095,308,000 | 339,210 | 19,177,037 | 2 | 27.6 |
| 12 | 200 | 200 | 52,111,382,400 | 784,760 | 111,395,014 | 2 | 142.9 |
| 13 | 270 | 270 | 838,312,675,200 | 1,077,448 | 506,810,973 | 2 | 585.8 |
| 14 | 231 | 231 | 9,220,920,508,800 | 946,372 | 1,878,183,160 | 2 | 2,042.3 |
| 15 | 147 | 294 | 71,337,269,203,200 | 549,940 | 6,060,613,845 | 2 | 6,516.2 |
| 16 | 64 | 256 | 389,904,907,392,000 | 218,884 | 15,851,554,125 | 2 | 16,532.6 |
| **≤ 16** | **1062** | **1401** | | | | **2** | **25,851.8** |

CPU per graph grows by a factor of 4–6 per extra edge: 8.8, 44.3 and 258 s at $m=14$, 15 and 16.

## Checks [computation]

- **Rerun from scratch:** `--recheck 10 --seed 514` drew 10 complete graphs with $m=11,12,14,14,14,14,15,15,16,16$ (18 runs). It reran them without the cache, using the current `s7_graphs.c` (after 830795d1). Every run's output equals the cached one apart from CPU. The 10 `rerun … = cached` lines are at the end of [logs/s7_graphs11.log](logs/s7_graphs11.log), and the run took ≈ 478 CPU-s. This check covers both the resume and the binary change.
- **Regression:** the `--max-n 9` run reproduces every row and witness line of [logs/s7_graphs.log](logs/s7_graphs.log) apart from the CPU column. `run_s7_11.sh` compares them with `cmp`.
- The survey re-evaluates each graph's attaining order directly in Python (`rule_masks`, `split_sums`). It asserts that tails = representatives × $(m-1)!$, both per run and per graph.
- The new options were tested on $n=10$ graphs with a fresh cache. `--max-m 14 --graphs` gave rows identical to [logs/s7_graphs10.log](logs/s7_graphs10.log) for the graphs `IB??WWbR?` ($m=12$) and `IL???\Mb_` ($m=14$), and listed the $m=15$ graph as not run. Then `--chunks 0` followed by a full resume gave the logged row of `I_?A\_{N?` ($m=15$, two runs), and `--recheck 1` reproduced it.

## $m=17$: all 24 graphs [exact computation]

The 24 graphs with $m=17$ (ids in [§ Not finished](#not-finished-m19-measured-cost-computation), 8 runs each) were run in three parts with [§ Resume](#not-finished-m19-measured-cost-computation), using `s7_graphs.c` and `s7_graphs.py` as on main, unchanged. Every graph has all 8 runs and max $B=2$. Each part's file has the per-graph rows, the commands, a cache-only replay and a fresh empty-cache rerun of some runs.

| part | graphs | runs | edge-order orbits | pattern orbits | prefix nodes | max $B$ | CPU-s |
|:---|:---|---:|---:|---:|---:|---:|---:|
| A, [S7graphs11_m17a.md](S7graphs11_m17a.md) | #1 #4 #7 #10 #13 #16 #17 #22 | 64 | 533,531,142,144,000 | 22,170 | 12,736,509,191 | 2 | 14,058.3 |
| B, [S7graphs11_m17b.md](S7graphs11_m17b.md) | #2 #5 #8 #11 #14 #19 #20 #23 | 64 | 585,402,225,408,000 | 22,214 | 13,590,210,879 | 2 | 15,832.6 |
| C, [S7graphs11_m17c.md](S7graphs11_m17c.md) | #3 #6 #9 #12 #15 #18 #21 #24 | 64 | 351,982,350,720,000 | 15,794 | 12,207,737,337 | 2 | 13,351.8 |
| **$m=17$** | **24 graphs** | **192** | **1,470,915,718,272,000** | **60,178** | **38,534,457,407** | **2** | **43,242.7** |

The total row is the survey's `totals by (n, m)` line, `n=11 m=17 24 … 60178 … 38534457407 43242.7 192 2`. To reproduce it from alpha2/, put `cat logs/s7_graphs11.jsonl logs/s7_graphs11_m17a.jsonl logs/s7_graphs11_m17b.jsonl logs/s7_graphs11_m17c.jsonl` into a cache. Then run § Resume with `--max-m 17` and the 24 ids in survey order. It prints all 24 rows and witnesses and starts no run (9 s here; the cache is unchanged afterwards). CPU is measured on the shared host, so it is a measurement only.

**[Proved from the computation, via S7graphs.md]** So Conjecture S7 holds for these 24 graphs and every edge-first priority rule, and $x(V)\le2$ holds on their complements. With § Results, this covers all **1086** eleven-vertex graphs of odd girth at least seven with $m\le17$.

**Projection check [measurement only].** The six sampled $m=17$ graphs (#1 #5 #9 #14 #17 #21) took 1,576.5, 881.9, 1,289.6, 1,653.2, 3,282.1 and 2,281.2 CPU-s. That is 2.71, 1.35, 1.56, 1.06, 0.53 and 0.55 times their chunk-0 projections in the table below, so #1 fell outside the stated factor 2.5. The cheap projections came out low and the two dear ones high. All 24 graphs took $4.3\cdot10^4$ CPU-s, against the $5\cdot10^4$ estimate.

<a id="not-finished-m--18-measured-cost-computation"></a>

## Not finished: $m=19$, measured cost [computation]

**Graph ids.** These are the 32 graphs with $m\ge17$, numbered within each edge count in survey order. That order is the order of `graphs_by_size(11)`, and the survey prints it in the `not run` lines of [logs/s7_graphs11.log](logs/s7_graphs11.log). The $m=17$ graphs are finished ([§ $m=17$](#m17-all-24-graphs-exact-computation)), and so are all six $m=18$ graphs (parts [E](S7graphs11_m18e.md), [F](S7graphs11_m18f.md) and [G](S7graphs11_m18g.md), mostly in threshold mode). Their ids stay here because the parts number them this way. Only the two $m=19$ graphs are not finished.
- $m=17$ (8 runs each, **finished**): #1 `JWDC?SIDWj?`; #2 `J_CaKOKKXd?`; #3 `J_CaCWKKhd?`; #4 `J??EEGyN@w?`; #5 `J??ZCr_EbG_`; #6 `JB?_WYB_qP_`; #7 `JW?I_STDSP_`; #8 `JW?G_KXPkq?`; #9 `JL??WWKO{F?`; #10 `JL????NRs]?`; #11 `JG?e?s[FCB_`; #12 `J??F?w[NEB?`; #13 `J??JeGwMCH_`; #14 `JG??DC]VC{?`; #15 `J??@F?]Few?`; #16 `J???]C{NF_?`; #17 `JB??WYBJME?`; #18 `JG?i_oW_{J?`; #19 `` JG?aooW`[J? ``; #20 `JG??@LWfc{?`; #21 `JB??@@Mbs]?`; #22 `JG??@K]uC{?`; #23 `JB??@?Nbu[?`; #24 `J??HhjGqF_?`.
- $m=18$ (16 runs each; all six **finished**: #1 and #6 in [part E](S7graphs11_m18e.md), #2 and #5 in [part F](S7graphs11_m18f.md), #3 and #4 in [part G](S7graphs11_m18g.md)): #1 `J_QO__fIpU?`; #2 `J?A^?oWWZB?`; #3 `` J_??AMwN`{? ``; #4 `JWOGOkUDcB_`; #5 `JW??A?^Fs{?`; #6 `JW?GOkUQ[k?`.
- $m=19$ (32 runs each): #1 `` Jk???{]J`[? ``; #2 `JW??ww[O{w?`.

**Measured cost [measurement only].** For eight of these graphs, one run (chunk 0) was made with the current binary on the same shared host, at load 8–26. These runs are in the committed cache, and the survey reuses them. "Projected" is $k\times$ the chunk-0 CPU, where $k=2^{m-14}$ is the number of runs. That is the `projected_cpu_s` in the `not run` lines of the log. Every measured run has $B=2$. By itself that says nothing about the graph's other runs, so no claim is made here for the two graphs with $m=19$. The six $m=17$ rows were finished later; their full results and a comparison with these projections are in [§ $m=17$](#m17-all-24-graphs-exact-computation). Of the sampled graphs, $m=18$ #1 was finished later in part E.

| $m$ | graph | runs $k$ | chunk-0 prefix nodes | chunk-0 CPU-s | projected CPU-s per graph |
|---:|:---|---:|---:|---:|---:|
| 17 | #1 `JWDC?SIDWj?` | 8 | 97,724,494 | 72.7 | 581 |
| 17 | #5 `J??ZCr_EbG_` | 8 | 80,716,878 | 81.5 | 652 |
| 17 | #9 `JL??WWKO{F?` | 8 | 110,658,640 | 103.1 | 825 |
| 17 | #14 `JG??DC]VC{?` | 8 | 168,915,949 | 194.4 | 1,555 |
| 17 | #17 `JB??WYBJME?` | 8 | 501,439,081 | 776.9 | 6,215 |
| 17 | #21 `JB??@@Mbs]?` | 8 | 318,245,447 | 520.6 | 4,165 |
| 18 | #1 `J_QO__fIpU?` | 16 | 1,099,223,819 | 673.3 | 10,772 |
| 19 | #1 `` Jk???{]J`[? `` | 32 | 618,833,346 | 290.7 | 9,301 |

How far to trust one chunk: on the 211 complete graphs with $m=15$ and $m=16$, a graph's total prefix nodes were 0.58–2.45 times $k\times$ its chunk-0 nodes (median 1.0). The CPU per node also varies, with host load and with the graph: the median was 1.2 µs, the range 0.8–2.0 µs. So each projection is good to about a factor of 2.5.

- $m=17$: the six projections run from 0.6k to 6.2k CPU-s and average 2.3k. That puts all 24 graphs at roughly $5\cdot10^4$ CPU-s. Only 6 of the 24 graphs were sampled, so this could be off by a factor of 2. Graphs later in survey order cost more in this sample (#17 and #21 against #1–#14). So a split of the $m=17$ graphs into follow-ups should be balanced by these numbers, not by count. (The three parts were split this way. All 24 graphs took 43,242.7 CPU-s; see [§ $m=17$](#m17-all-24-graphs-exact-computation).)
- $m=18$: about $1.1\cdot10^4$ CPU-s per graph, from one graph, so roughly $6\cdot10^4$ for all six. (Parts E, F and G finished all six in 20,600.1 CPU-s, mostly in threshold mode: E's #1 and #6 took 12,934.8, F's #2 and #5 2,108.1, and G's #3 and #4 5,557.2; part E's #1, the graph sampled here, took 9,061.3. See [S7graphs11_m18e.md](S7graphs11_m18e.md), [S7graphs11_m18f.md](S7graphs11_m18f.md) and [S7graphs11_m18g.md](S7graphs11_m18g.md).) $m=19$: about $9\cdot10^3$ per graph, from one graph, so roughly $2\cdot10^4$ for both. The measured chunks took 0.47 µs per node ($m=19$ #1) up to 1.6 µs per node ($m=17$ #17), so the $m=19$ CPU projection may be low. In nodes, $m=18$ #1 and $m=19$ #1 project to $1.8\cdot10^{10}$ and $2.0\cdot10^{10}$ per graph. All 64 graphs with $m=16$ took $1.6\cdot10^{10}$ together.
- The chunk-0 run of $m=18$ #4 `JWOGOkUDcB_` did not finish within 24 minutes, so it has no number. (Part G later ran it in threshold mode: chunk 0 took 67.2 CPU-s, all 16 runs 4,456.3.)

**Resume, for a follow-up that takes graphs $G_1,\dots,G_r$.** Runs already in the cache are reused. The survey prints a row and a witness for each listed graph once all its runs are present, and asserts max $B=2$ (or flags `MAX B EXCEEDS 2`):

```sh
cp logs/s7_graphs11.jsonl $TMPDIR/cache11.jsonl
cc -O3 -std=c11 -Wall -Wextra -Werror s7_graphs.c -o $TMPDIR/s7-graphs
python3 -IB s7_graphs.py survey $TMPDIR/s7-graphs --max-n 11 --min-n 11 --max-m 19 \
    --graphs 'G1' 'G2' ... --jobs 4 --cache $TMPDIR/cache11.jsonl
```

Quote the graph6 strings in single quotes, since some contain `` ` `` or `\`. Rerunning the same command resumes after an interruption, because each run is appended to the cache as soon as it finishes.

## Reproduction

```sh
./run_s7_11.sh 4 > $TMPDIR/s7_11.log    # from the committed cache: regression, survey rows, rerun of 10 graphs
./run_s7_11.sh 4 $TMPDIR/empty.jsonl    # recompute every run with m <= 16 (about 2.6e4 CPU-s)
```
