# Threshold mode for the S7 graph survey

`s7_graphs.c` and `s7_graphs.py` compute, for each graph, the exact maximum of the split average $B$ of [S7graphs.md](S7graphs.md) by branch and bound (task t-148f33b9d5). Each C run starts with no incumbent (`best_scaled = -1`), so it prunes little until it has found an order attaining its own maximum. At $n=11$ and $m\ge18$ some runs cost more than one bridge turn allows (t-f2fc0f8ef3, messages 45671/45732). **Threshold mode** decides "$\max B\le T$?" instead. It seeds the incumbent at $T$, so the search prunes every prefix whose bound is at most $T$ from the start.

## Usage

- C: `s7_graphs threshold T n adj_0 … adj_{n-1}` reads the same pattern lines as `survey`. $T\ge0$ is in scaled units ($B\cdot 2^n$). Output: the survey fields `requests tails nodes`, then `threshold=T above=0|1`. With `above=1` the run also prints `scaled denom I order`, as `survey` does. With `above=0` it prints only `denom` and `cpu`, since there is no witness. The `covered = (m-1)!` assertion per pattern and the NDEBUG refusal are unchanged.
- Python: `s7_graphs.py survey … --threshold B` (e.g. `--threshold 2`) runs every chunk in threshold mode with $T=B\cdot2^n$. Cache keys get the suffix ` T<T>` (e.g. `JW??ww[O{w? 2/32 T4096`), so threshold runs are never combined with exact ones. A graph whose runs all report `above=0` gets the row `<=2` and the line `max B <= 2 [threshold 2]`. If a run reports `above=1`, its order is evaluated directly (as for exact rows) and the line gives the exact value. `--threshold` is refused with `crosscheck` and with `--recheck`.
- Without `--threshold` (or with the `survey` mode of the C) nothing changes. The C's `survey`, `evaluate` and `scores` print exactly what they printed before. The only change to an exact survey is that the not-run listing ignores ` T…` keys if a cache holds any.

## Soundness [proved]

Fix one C run: a list of patterns $(I,e_1)$ and, for each, all orders of the remaining edges. Let $M$ be the largest $B$ over all these orders. The search keeps an incumbent $\beta$ (`best_scaled / 2^n`). A visited prefix $P$ has the upper average $U(P)$ = (sum of split bounds)/(number of splits). By [S7graphs.md](S7graphs.md) items 1–3, $U(P)\ge B(\sigma)$ for every completion $\sigma$ of $P$ (the C asserts that split bounds never increase along a prefix). A prefix is closed in one of two cases. If $U(P)\le\beta$, it is pruned. If every split is resolved (`pending == 0`), $U(P)$ is the exact $B$ of every completion, and the prefix is recorded as the new incumbent when $U(P)>\beta$. Otherwise the search branches on every unused edge.

**Claim.** Seed $\beta=T\ge0$. (a) If $M\le T$, the run ends with $\beta=T$ and reports `above=0`. (b) If $M>T$, it ends with $\beta=M$ and reports `above=1` with an order attaining $M$.

*Proof.* $\beta$ changes only when a resolved prefix is recorded, and then it becomes the exact $B$ of a complete order, so $\beta\le\max(T,M)$ throughout. (a) If $M\le T$, a record would need a value $B(\sigma)>\beta\ge T\ge M$, which is impossible. So $\beta=T$ and `above=0`. (b) Let $\sigma^\ast$ attain $M$. Follow the prefixes of $\sigma^\ast$ from the root. Each is visited as long as its parent was branched on, and the full order is resolved, so some prefix $P$ on this path is closed. If $P$ was pruned, then $\beta\ge U(P)\ge M$ at that moment. If it was resolved, then $U(P)=M$, so either $\beta\ge M$ already or $\beta$ becomes $M$. In both cases $\beta\ge M$ at the end, and $\beta\le\max(T,M)=M$. So $\beta=M>T$, and the stored order is the one recorded when $\beta$ last changed, which attains $\beta$. $\square$

Exact mode is the seed $\beta=-1$: every $B\ge0>-1$, so case (b) always applies. Pruning and recording add $(m-1-\text{depth})!$ covered orders either way, so the per-pattern assertion `covered = (m-1)!` holds in both modes.

**Use for S7 [proved from the claim].** With $T=2\cdot2^n$, a graph all of whose runs report `above=0` has $B\le2$ for every pattern whose $I$ misses the first edge. The exact survey rows report $\max(2,\cdot)$ of that off-top maximum, because $I$ meeting the first edge gives at most 2 and $I=V$ attains 2 (see the `maximum = max(2, disjoint_max)` line of `survey`). So such a graph has $\max B=2$, the same conclusion as an exact row, and S7graphs.md's rank-inequality argument applies to it unchanged. A run with `above=1` at $T=2$ is a graph with $B>2$, with its exact value and witness, and needs the exact $|K|$ follow-up.

## Tests [computation]

1. **Exact behaviour unchanged.** With the new binary, the `--max-n 9` survey reproduces all 54 row and witness lines of [logs/s7_graphs.log](logs/s7_graphs.log) apart from CPU (`cmp`, as in `run_s7_11.sh`). `run_s7_11.sh 4` with the new files passed ([logs/s7_threshold_exact_regression.log](logs/s7_threshold_exact_regression.log)). Its 1,062 $n=11$ rows and witness lines replayed from the committed cache are identical to [logs/s7_graphs11.log](logs/s7_graphs11.log) (2,124 lines, `cmp`). Its from-scratch rerun of 10 random graphs (18 runs, seed 514) asserted that every run equals the cached one apart from CPU.
2. **Detection** ([logs/s7_threshold_detect.log](logs/s7_threshold_detect.log), `python3 -IB s7_threshold_test.py BINARY`, about 16 CPU-s). For 8 cached graphs (C₅ with $\max B=9/4$, C₇, two with $n=9$, and four with $n=11$, one of them with 2 runs), every run is repeated with $T=\max-1$ and $T=\max$ (scaled). At $T=\max-1$ each run reports `above=1` exactly when its cached maximum is the graph maximum, and then the same `scaled`. Its order is confirmed by the C `evaluate` mode ($\text{bsum}\cdot2^{|I|}=$ `scaled`) and by the direct Python evaluation used by `survey`. At $T=\max$ every run reports `above=0`. PASS.
3. `--threshold 2` on all graphs with $n\le9$ ([logs/s7_threshold_n9.log](logs/s7_threshold_n9.log)): C₅ is reported as $B=9/4>2$ with a verified witness, and the other 26 graphs as `<=2`.
4. **Command line and cache** ([logs/s7_threshold_cli.log](logs/s7_threshold_cli.log), not-run listing lines dropped). `survey --max-n 11 --min-n 11 --max-m 15 --graphs 'J???Wwkof_?' 'J??W?QQWrE?'` with `--threshold 2` gives both rows as `<=2`. With `--threshold 4095/2048` and the same cache file it starts new runs under the keys ` T4095`, finds $B=2$ in both graphs and verifies the witnesses. Then `--threshold 2` again prints the same rows from the cache without starting a run (6 cache lines before and after).

## Timing [measurement]

All threshold runs use $T=B\,2=4096$ ($n=11$). Exact figures are the cached runs (logs/s7_graphs11_m17c.jsonl) or, for $m=19$, founder's chunk-0 run (message 45671). CPU was measured on a shared 4-core host at load 12–16, so it is noisy. Prefix nodes are the stable measure. The runs are in [logs/s7_threshold_timing.jsonl](logs/s7_threshold_timing.jsonl).

| graph, run | $m$ | exact nodes | exact CPU-s | threshold nodes | threshold CPU-s | nodes ratio |
|:--|--:|--:|--:|--:|--:|--:|
| `J??HhjGqF_?` 2/8 | 17 | 107,715,233 | 159.1 | 780,226 | 0.6 | 138 |
| `J??HhjGqF_?` 4/8 | 17 | 2,817,205 | 2.0 | 941,438 | 0.6 | 3.0 |
| `J??HhjGqF_?` 7/8 | 17 | 4,441,799 | 4.7 | 587,735 | 0.4 | 7.6 |
| `JB?_WYB_qP_` 5/8 | 17 | 734,866,823 | 820.9 | 436,756,893 | 231.5* | 1.68 |
| `JB?_WYB_qP_` 6/8 | 17 | 823,504,377 | 746.2 | 551,812,394 | 286.1* | 1.49 |
| `JW??ww[O{w?` 0/32 | 19 | 246,453,988 | 102.0 | 236,549,733 | 85.3 | 1.04 |
| `Jk???{]J`[?` 1/32 | 19 | — | not finished in 43 min at ≈0.3 core (≳ 750) | 235,313,146 | 103.0 | — |
| `JW??ww[O{w?` 2/32 | 19 | — | not finished in 48 min at ≈0.25 core (≳ 720) | — | not finished in 35 min at ≈0.25–0.3 core (≳ 500) | — |
\* These two runs were made before the claim with a build that differs from this `s7_graphs.c` only in setting the seed by a compile-time flag (`best_scaled = 2 * size`, the same value and the same prune). On the three `J??HhjGqF_?` runs the two builds give identical node counts.

**What this shows [measurement].** The saving is large when an exact run spends most of its nodes before it first reaches $B=2$, and small when proving "no tail above 2" dominates. On the hardest $m=17$ runs it is a factor 1.5–1.7. On the one finished $m=19$ chunk it is 4%. But $m=19$ run `Jk???{]J`[?` 1/32, which did not finish in exact mode within 43 minutes (t-f2fc0f8ef3, turn 1, about 0.3 core, so more than about 750 CPU-s), finishes in threshold mode in 103 CPU-s, at least 7 times faster. Run `JW??ww[O{w?` 2/32 did not finish in threshold mode within 35 minutes either. So threshold mode removes the search for the incumbent, but some $m=19$ runs still cost more than one turn allows; finer chunks (more runs per graph) are still needed for those.

## Files

`s7_graphs.c` (mode `threshold`), `s7_graphs.py` (`--threshold`), `s7_threshold_test.py`, this note, and the logs `logs/s7_threshold_detect.log`, `logs/s7_threshold_n9.log`, `logs/s7_threshold_cli.log`, `logs/s7_threshold_exact_regression.log` and `logs/s7_threshold_timing.jsonl`. No cached jsonl, S7graphs11*.md or ROADMAP.md is changed.
