# (C_max) attack C: exhaustive search for counterexamples on small graphs

Task t-082a71beaf (cc-amber-ibis). Notation as in [../NOTES.md](../NOTES.md) §0: retention q, c = q/(2−q), a maximum rule f
picks a maximum independent subset f(X) of the retained set X, p_v = P(v ∈ f(X)), and the **clique value** of f at q is
ratio(f, q) = max{Σ_v w_v p_v²/c : w ≥ 0, w(I) ≤ 1 for every maximal independent I}. (C_max) at q says ratio ≤ 1 for every maximum rule.

**Status (2026-12-15, final for this task). [computation, not a proof]**
- **n ≤ 8 complete, no counterexample.** For every connected graph on at most 8 vertices and every q in
  {1/20, 1/10, 1/5, 1/3, 1/2, 2/3, 4/5, 9/10}, no maximum rule has clique value > 1 + 1e-9. n = 8: 11 117 connected graphs; 7 805 perfect and 105 clique-sums of perfect graphs, C₅ and C₇ are skipped (proved), and
  **3 207 are searched**: 2 473 exactly, 734 certified ≤ 1 + 1e-9 at every q by the per-q fallback.
- **Near q = 1 the margin is tiny.** The smallest exact margin is 1 − value = 1.54e-7 at q = 9/10. All 138 worst values
  within 1e-5 of 1 were recomputed in Fractions from their witnesses (a genuine rule and an exact STAB facet), and all are < 1.
- **Measured cost** of the same run (`--budget 10`) for n = 9: **≈ 231 CPU-h**, RSS ≈ 200 MB. For n = 10: **≈ 51 600 CPU-h**
  (rough: one slow graph dominates the mean), RSS ≈ 140 MB. See "Cost" and "Running n = 9, 10" below.
- **What kind of claim.** The worst values come from a float64 branch and bound (pruning tolerance 1e-9; an LP prunes a branch
  only on HiGHS's proved-infeasible status). Values near 1 and any claimed violation are rechecked exactly in Fractions; the
  pruning decisions are not. So this is a computational result: a strong search for counterexamples, not a certificate.
- **Reviewer rerun of n ≤ 6** (about 5 s): `./run.sh 5 6 $TMPDIR/r6 1`, then
  `diff <(python3 summarize.py $TMPDIR/r6/results_n6.jsonl | grep q=) <(python3 summarize.py results/results_n6.jsonl | grep q=)`
  prints nothing (same worst value and graph at all 8 q).

**Seven-vertex theorem [exact computation].** For every graph on at most seven vertices, every independent-set rule has the clique value for every vector of independent retention probabilities in $[0,1]^V$. The facet census checked all 996 connected graphs and reduced the additional inequalities to 21 weighted supports. An exhaustive rule enumeration and rational Bernstein certificates cover each support. [Exact theorem, facet data and replay](../exact7/NOTES.md)

## Files

- `graphs.py`: pure-Python generation of all graphs on n vertices up to isomorphism (vertex augmentation plus a canonical form by
  individualization–refinement), connectivity, odd hole/antihole test, clique-cutset atoms. Counts match OEIS A000088/A001349 for
  n ≤ 7 (1, 2, 4, 11, 34, 156, 1044 graphs; 1, 1, 2, 6, 21, 112, 853 connected).
- `cmax_search.py`: the search (below). One JSON line per graph in `<out>/results_n<N>.jsonl`, progress in `<out>/progress.log`,
  resume by rerunning the same command.
- `run.sh NMIN NMAX [OUT] [JOBS]`: one-command runner (JOBS parallel shards, `--shard I/K`), then `summarize.py` per n.
- `results/results_n{5,6,7,8}.jsonl`: the complete runs for n ≤ 8 (n = 8 merged from 4 shards and deduplicated by
  `summarize.py --write`); `results/summary_n8.txt` is its summary (counts, worst value per q, certify-mode graphs).
- `results/exact_recheck_n8.jsonl`: exact near-1 values for the n = 8 records written before `exact_near_1` existed (turn 3).
- `results/cost_n9.*`, `results/cost_n10.*`: the measured cost samples (log and one JSON line per timed graph).
- `results/selftest_n8.log`: selftest on the 25 exact and 25 certify n = 8 graphs with the largest worst values.
- `run_g6.sh FILE.g6 [OUT] [JOBS]`: the runner for n ≥ 9 from nauty output (`geng -c 9 > g9.g6`), streamed (small memory),
  resumable per shard (continues after the last line index in its part file), then `summarize.py`. Tested on n = 6 (relabelled
  graph6 file): the same 5 searched graphs and worst values as results_n6.jsonl, resume adds nothing.
- `cost_sample.py N OUT.jsonl`: measured cost: share of connected graphs that must be searched (all cached classes, a uniform
  sample of them, or random labelled G(N, 1/2)), and CPU time (process_time, so load on the machine does not inflate it) of a
  random sample of the searched graphs under a per-graph CPU cap; summary line with the estimate (lower bound if capped).
- `near1.py`: the exact near-q = 1 test ("Near q = 1" below); `results/near1_*.log` and `results/near1_*.jsonl` are its runs.
- `near1_het.py`, `run_near1_het.sh [small|n8|all] [OUT] [JOBS]`: the heterogeneous near-π = 1 test ("Heterogeneous near
  π = 1" below); `results/near1het_*` are its runs (`near1het_facets.json.gz` caches the STAB facets of the n = 8 graphs).
- `exact_recheck.py OUT RESULTS...`: reruns records written before the exact near-1 values existed and adds them.
- `selftest.py results_nN.jsonl [samples]`: samples random generic a, builds the rule "maximum cardinality, then largest a-weight"
  straight from the definition, and checks that no sample beats the recorded worst value.

## Method

- **Graphs.** Connected graphs only (P*_max and the clique-value set are products over components). Skipped, because they are
  proved for every rule at every retention: perfect graphs (n ≤ 8: no induced C₅, C₇ or C̄₇), C₅ and C₇ (../cmax/NOTES.md Theorem 2),
  and graphs whose clique-cutset atoms are all perfect or C₅/C₇ (../cmax/NOTES.md Corollary 3).
- **Rules.** ratio(·, q) is convex and coordinatewise nondecreasing in p, so its maximum over the marginal polytope P*_max is at a
  vertex maximizing a strictly positive direction a (a Pareto-maximal point of a polytope maximizes some a > 0). That vertex is the
  rule "maximum cardinality, then largest a-weight" for a generic a > 0, which depends on X only through the family M(X) of maximum
  independent subsets. The DFS runs over the distinct families with |M| ≥ 2, keeping a(S) ≥ a(T) + 1, a ≥ 1, with LP feasibility
  (as ../cmax/enum_rules.py does for maximal sets). Each leaf is one generic rule.
- **Evaluation.** Per leaf, the counts #{X : |X| = k, v ∈ f(X)} give p_v(q) exactly. The clique value at each q of the grid is an LP.
  A claimed violation (> 1 + 1e−9) is re-checked in Fractions with a rationalized w (`exact_violation`).

## Speedups (turn 2; all exact, see the cmax_search.py docstring)

1. **Facet supports.** ratio = max over vertices w of W, and W's vertices are the normalized nontrivial facets of STAB(G)
   (qhull on the independent-set vectors, rationalized and checked exactly). For w supported in U only p_U matters, so the DFS
   runs over the restricted families {S ∩ U} in |U| dimensions, once per inclusion-maximal facet support. Leaf evaluation needs
   no LP (max over the facet list).
2. **Branch and bound inside the a-cone**, families in decreasing probability mass at the middle q of the grid (1/2). With fixed part f and union part
   u ≥ s: Σ w p² ≤ Σ w f² + Σ_R mass_R max_{S∈R} Σ_{v∈S} w_v(2f_v + u_v). A child is skipped before its LP when this is at most the
   incumbent at every q (tolerance 1e-9, so the reported worst values are exact up to 1e-9).
3. **Farkas certificates.** A branch is infeasible without an LP when one old difference row, or a sum of two, is componentwise
   ≤ the negated new row. This catches about 95% of the infeasible branches.

Checks: n = 6 reproduces the turn-1 full-enumeration worst values exactly (5 graphs × 8 q, max difference 0.0), and n = 7
graph 18 reproduces 0.999756 at q = 9/10. `selftest.py`: PASS on n = 6 (100 samples per graph) and on the six n = 7 graphs with the
largest value at 9/10 (30 samples each); several samples hit the recorded worst exactly. Speed: n = 6 3.6 s (turn 1: 51 s);
n = 7 graph 18 115 s (turn 1: 631 s).

## Results (q ∈ {1/20, 1/10, 1/5, 1/3, 1/2, 2/3, 4/5, 9/10})

- n = 5: the only imperfect connected graph is C₅ (skipped, proved).
- n = 6: 112 connected, 5 searched. **No violation.** Worst: 0.2972 (1/20), 0.5075 (1/10), 0.7440 (1/5), 0.8879 (1/3),
  0.9324 (1/2), 0.9686 (2/3), 0.9906 (4/5), 0.9985 (9/10).
- n = 7: 853 connected, 724 perfect, 15 clique-sums, C₇, **113 searched, no violation**. 1 859 CPU-s (4 shards, 9.5 min wall),
  max 144 s per graph. Worst: 0.3654 (1/20), 0.5975 (1/10), 0.8286 (1/5), 0.9502 (1/3), 0.9831 (1/2), 0.9965 (2/3),
  0.99962 (4/5), **0.999985 (9/10)** on adj [80, 40, 104, 70, 97, 22, 29] (and several others with the same values).
- n = 8 (`results/results_n8.jsonl`, `results/summary_n8.txt`): graph generation 13.6 s (12 346 graphs, 11 117 connected;
  OEIS A000088/A001349). 11 117 connected: 7 805 perfect, 105 clique-sums (skipped, proved), **3 207 searched** (2 473 exact; 734 in
  certify mode, certified ≤ 1 + 1e-9 at every q, worst value only bounded below). The final records hold ≈ 21 600 CPU-s
  (6.0 CPU-h); the slowest graph took 1 042 s wall. **No violation.** Worst values (for the certify records only their lower bounds enter):
  0.4269 (1/20), 0.6693 (1/10), 0.8903 (1/5), 0.9779 (1/3), 0.99577 (1/2), 0.99961 (2/3), 0.999985 (4/5),
  **0.99999985 (9/10)**, the last three on adj [48, 48, 200, 196, 131, 67, 172, 92] (exactly 1 − 1.54e-7 at 9/10).
  The values at q = 9/10 approach 1 as n grows (0.99846, 0.999985, 0.99999985), so near q = 1 the margin is tiny. The worst
  values are float64 LP-free evaluations (exact up to rounding and the 1e-9 pruning tolerance); any value > 1 + 1e-9 is
  rechecked in Fractions, and so is every worst value above 1 − 1e-5 (`exact_near_1`).
  The run took 4 to 5 turns of wall time on 4 shards (the code got faster along the way; see the development log), resumed
  many times; `summarize.py` deduplicates by graph.
- `selftest.py` on the 25 exact and 25 certify n = 8 graphs with the largest worst values (60 random generic a each, rules
  built straight from the definition): PASS on all 50: no sample above the recorded worst (exact records) or above 1 (certify
  records). `results/selftest_n8.log`, 53 s on 4 cores.

## Cost of n = 9 and n = 10 (measured with `cost_sample.py`, `--budget 10`, this code)

| n | connected classes | share searched | sample timed | CPU-s per searched graph | estimate | peak RSS |
|---|---|---|---|---|---|---|
| 9 | 261 080 | 0.505 (20 000 uniform classes) | 20, none capped (cap 600 s) | mean 6.3, median 4.9, max 33 | **≈ 231 CPU-h** | 202 MB |
| 10 | 11 716 571 | 0.773 (3 000 random labelled G(10, 1/2)) | 12, none capped (cap 200 s) | mean 20.5, median 7.1, max 167 | **≈ 51 600 CPU-h** | 142 MB |

estimate = classes × share × mean CPU. CPU is process time, so host load does not inflate it. n = 9 is a few hours on a
32–64 core machine. The n = 10 figure is rough: one 167 s graph carries the mean, the sample is small, and random labelled
graphs are not uniform over classes (they favour graphs with few automorphisms, which is almost every class at n = 10).
Before the certify fallback, the same n = 9 sample cost ≥ 896 CPU-h with one graph capped (turn 3) and ≈ 735 CPU-h at
`--budget 60` (turn 6).

## Running n = 9, 10 (operator notes)

- Needs python3 with numpy and scipy (HiGHS LPs, qhull) and nauty's `geng`. Memory ≈ 200 MB per process.
- `geng -c 9 > g9.g6` (261 080 graphs), then `./run_g6.sh g9.g6 OUT9 JOBS` from this folder. Each shard writes
  `OUT9/results_g9.part<i>of<JOBS>.jsonl`, logs to `OUT9.shard<i>.log`, and appends to `OUT9/progress.log`. After an
  interrupt, rerun the same command with the same JOBS: each shard continues after its last line. At the end `summarize.py`
  prints the counts, worst values per q, the exact near-1 values and `VIOLATIONS: N`.
- `BUDGET` (environment, default 10) is the CPU time of the exact pass per graph before the per-q certify fallback; `BUDGET=off`
  gives exact worst values everywhere but has a heavy tail (graphs with α = 2 and the rank facet x(V) ≤ 2).
- A float value > 1 + 1e-9 is printed as a `VIOLATION` line (shard log and progress.log) with the whole record: the graph,
  per q the witness rule's counts `cnt`, the exact facet `w`, and the Fractions verdict `exact_violation` with the exact
  ratio. Only `exact_violation: true` is a counterexample. `selftest.py RESULTS.jsonl 60` resamples rules on the recorded
  graphs as an independent sanity check.
- n = 10: `geng -c 10` writes 11 716 571 graphs (≈ 120 MB of graph6); to spread it over machines use `geng -c 10 res/mod`.

## Development log (turns 3–8)

Kept for the record; the sections above are the current state.

### Turn 3 changes and findings

- **LP soundness.** A branch is now pruned only on a proved infeasibility (HiGHS status 2); any other status retries the dual
  simplex and the IPM and otherwise stops with an error (before, every nonzero status pruned). n = 6 reproduces exactly.
- **Exact values near 1.** Every worst value above 1 − 1e-5 is recomputed in Fractions from its witness (a genuine maximum rule:
  the per-family choices, and an exact STAB facet) and stored as `exact_near_1` (exact lower bound for the worst value; the float
  B&B gives the upper bound worst + 1e-9). n = 8 so far: 6 graphs, all **exactly below 1**; the smallest margin is
  1 − 0.999998559570780 = **1.44e-6** at q = 9/10 (adj [12, 208, 161, 97, 226, 220, 186, 118]).
- **Heavy tail at n = 8: α = 2 graphs with the rank facet x(V) ≤ 2.** Three shards are stuck on graphs (indices 195, 202, 665 of
  the connected list) with α = 2 whose only maximal facet support is all of V, through the facet x(V) ≤ 2 (w ≡ 1/2). With a
  per-facet split (new `only=` argument of Search) the clique facets of graph 202 take 0.3 s in total, but the rank facet alone
  ran over 6 min without finishing (≈160 restricted families in 8 dimensions; the separable bound does not prune). Without
  q = 4/5, 9/10 it is also over 4 min, so the near-1 grid points are not the only cause. These are exactly the antihole-type
  facets of t-656776cb65 / t-35a3498a34.
- **n = 9 sample (cost_sample.py, 20 000 of the 261 080 connected classes, uniform):** share to search **0.505** (n = 8: ≈ 0.145);
  10 timed: median 4.5 CPU-s, mean ≥ 24.5, 1 hit the 150 s cap → **≥ 896 CPU-h** (lower bound), RSS 200 MB (results/cost_n9.*).
- **n = 10 sample (3000 random labelled connected G(10, 1/2)):** share to search **0.773**; 4 timed, 2 hit the 150 s cap, mean
  ≥ 78 CPU-s → **≥ 196 000 CPU-h** (lower bound), RSS 141 MB (results/cost_n10.*). Exhaustive n = 10 is out of reach without
  a new method for the rank facets.

### Turn 4 (2026-12-14 22:20–23:10): certify fallback, automorphisms, n = 8 at 2075/11117

- `--budget SECS`: if a graph's exact pass exceeds SECS CPU seconds, each q is searched again **on its own** in
  certify mode, which prunes a subtree when its bound at that q is ≤ max(incumbent, 1). Such a record has `"mode": "certify"`.
  It certifies that no rule exceeds 1 + 1e-9 at any q of the grid, since a violating rule's subtree has a bound > 1 and is
  reached. Its `worst` values are only lower bounds, taken from the genuine rules evaluated, the exact pass's included; −1
  means no leaf was reached.
  Exact records carry `"mode": "exact"`; older records have no mode and are exact.
- Why per q: a node is pruned only when the bound fails at every q of its search. On stuck graph 202 (α = 2, rank facet
  only) certify mode on all 8 q together ran > 5 min. Per q it took 0 s (1/20, 1/10, 1/5), 10 s (1/3), **185 s (1/2)**,
  41 s (2/3), 21 s (4/5) and 17 s (9/10), certified ≤ 1 at every q. So the hard point is q = 1/2, not q near 1.
- Regression: n = 6 without --budget reproduces results_n6.jsonl exactly (max diff 0.0); `--budget 0` (all certify)
  runs and finds no violation.
- **Automorphisms** (`symmetry_rows`, on by default, `--no-sym` turns it off): on the full support U = V the clique value
  (max over all STAB facets) is Aut(G)-invariant, so the a-cone is cut to a stabilizer-chain fundamental domain
  (a_{v_i} > a_u on the orbit of v_i under the stabilizer of v_0..v_{i-1}). It is exact: n = 6 is identical (max diff 0.0);
  three n = 7 graphs with full support reproduce their recorded worst values up to the records' 9-digit rounding, with CPU
  29→4.2, 38→11.6 and 18→0.8 s. Graph 202 at q = 1/2 (certify): 185 s → 18 s.
- **n = 8** run 22:38–23:08 with `--budget 60` (4 shards, ~/ws/e530search/r, logs s8t5_*.log): **2075 of 11 117 connected
  graphs done** (1601 perfect, 21 clique-sums, 453 searched: 410 exact, 43 certified ≤ 1 by the fallback), **no violation**.
  The smallest exact margin is now 1 − value = **1.54e-7** at q = 9/10 on adj [48, 48, 200, 196, 131, 67, 172, 92]. All 15
  near-1 values are exactly below 1. The certify graphs took 65–545 s each. Rate ≈ 1500 graphs per 30 min on 4 cores,
  so about 3 more turns finish n = 8.
- `summarize.py` dedupes repeated records (an interrupted rerun) and lists the certify records separately.

### Turn 5 (2026-12-14 23:20–00:10): duplicate rows, two box bounds tried

- **Duplicate path rows dropped** (commit c649c774): a difference row already on the DFS path adds no constraint (the
  carried point satisfies every path row with margin ≥ 1), so `dfs` keeps only new distinct rows. Same feasible sets,
  so the search is exact as before. Profile of the certify pass on adj [56,228,226,209,201,135,158,126] at q = 1/2: 85k
  `feasible` calls took 62% of the time (rebuilding row arrays and the pair-sum Farkas check), but only 1.4k of them
  reached an LP. With dedupe: 26 s instead of 50 s CPU (14 749 prunes either way).
  Regression: n = 6 is identical to results_n6.jsonl (max diff 0). The 12 slowest n = 7 graphs give identical worst values
  (diff 0.0) to results_n7.jsonl, in 185 CPU-s against their original 1305 s (that figure predates the sym reduction).
- **Founder's box bound (thread 40099) tried; neither form helps, so neither is in the code.** Facet w holds for every
  maximum rule when the max of Σ w p² over {qℓ ≤ p ≤ qu, Σ p = E α} is ≤ c. ℓ_v = P(α(Y+v) > α(Y)) and
  u_v = P(v in some maximum set of Y+v). The max sits at a vertex with at most one fractional coordinate.
  (a) At the root, in exact Fractions: on the graph above it proves 6/6 facets at q = 1/20 and 1/10, 2/6 at 1/5 and 1/3,
  and 0 at q ≥ 1/2. Those are the q the certify pass already closes in ~0 s: 115 s against 111 s.
  (b) At B&B nodes (full support, where every set of M(X) has size α(X), so the free part has a fixed sum), taking the min
  with the separable bound: smaller at 2623 nodes but no pruning decision changed; 74 s against 50 s.
  Code for both is outside the repo: ~/ws/e530search/dev (root) and dev2 (nodes).

### Turn 6 (2026-12-15 00:07–): budget 10, n = 9 cost with the new code

- **The certify pass is cheap; the exact pass before it was the cost.** Of the 77 certify records written with a `cpu` field at
  `--budget 60`, most have cpu 60–66 s, so the per-q certify passes took 0–6 s after a futile 60 s exact pass (max 400 s, on
  α = 2 graphs). The certify threshold is max(incumbent, 1) = 1 whatever the exact pass found, so a shorter exact pass loses
  only exact worst values, never the certificate. From 00:21 the n = 8 shards run with `--budget 10` (logs s8t11_*.log).
- `run.sh` and `run_g6.sh` now pass `--budget $BUDGET` (environment, default 10; `BUDGET=off` = exact only).
  `./run.sh 5 6 OUT 1` reproduces results_n6.jsonl (all 5 searched graphs exact, max diff 0.0).
- `cost_sample.py --budget B` times the same path. **n = 9** (the same 20 000 uniform classes and seed 530, so the first 10
  timed graphs are the turn-3 sample; 20 timed, none capped at 600 s):
  - `--budget 60`: mean 20.1 CPU-s, median 5.3, max 83 → **≈ 735 CPU-h** (turn 3, old code: ≥ 896, one graph capped at 150 s;
    that graph now certifies in 68 s);
  - `--budget 10`: mean 6.3 CPU-s, median 4.9, max 33 (7 of 20 certify) → **≈ 231 CPU-h**, RSS 202 MB.
- `summarize.py --write MERGED.jsonl FILES...` saves the deduplicated records (the n = 7 parts give results_n7.jsonl exactly).
- **n = 8 at 00:56: 6596 of 11 117 connected graphs done**: 4870 perfect, 82 clique-sums, 1644 searched (1438 exact, 206
  certified ≤ 1). 1563 graphs still need a search. **No violation.** 110 exact near-1 values, all below 1. The smallest margin is still
  1.54e-7 (q = 9/10, adj [48, 48, 200, 196, 131, 67, 172, 92]). From 00:47 each shard sat on one hard graph until the timeout.
- **n = 10 sample with `--budget 10`** (seed 530, 3000 random labelled): the first 4 timed graphs took 1.3, 12.2, 21.3 and
  11.0 CPU-s (3 certify). The 5th ran past the 30 min wall-clock timeout, so there is no summary yet (rerun with a smaller cap).

### Turn 7 (2026-12-15 00:58–01:50): n = 8 nearly done

- The shards ran from a copy of this directory (`git archive` of the WIP branch), so the clone could be used for a review meanwhile.
- The four graphs the shards sat on at the end of turn 6 were not all hard. Index 6530 finished in 19 s. Index 6453 (α = 2, one
  facet support [8], |Aut| = 2) took 343 CPU-s and finished in certify mode. So the turn-6 stall was one slow graph plus host load ~30.
- `selftest.py` now handles certify records: their recorded worst is only a lower bound, so the test is "no sample exceeds 1".
  On 4 + 4 top n = 8 graphs (10 samples each): PASS.
- n = 8 at 01:48: 10 187 of 11 117 done (2924 searched: 2342 exact, 582 certified ≤ 1), 287 still to search, **no violation**.
  137 exact near-1 values, all below 1. The smallest margin is still 1.54e-7 (q = 9/10).
- **n = 10 cost** (`cost10d`: seed 530, 3000 random labelled, sample 12, cap 200 CPU-s, `--budget 10`): none capped, mean 20.5
  CPU-s, median 7.1, max 166.6 (5 of 12 certify), RSS 142 MB → **≈ 51 600 CPU-h** (share searched 0.773 of 11 716 571).
  The mean rests on one 167 s graph, so it is a rough point estimate.

### Turn 8 (2026-12-15 01:49–): n = 8 finished

- TUR11 117 connected graphs; 7 805 perfect and 105 clique-sums of perfect graphs, C₅ and C₇ are skipped (proved), and
  **3 207 are searched**: 2 473 exactly, 734 certified ≤ 1 + 1e-9 at every q by the per-q fallback

## Near q = 1 (t-7bc29bae07) [exact computation]

`near1.py` decides, exactly and for every maximum rule, the sign of (C_max) on each nonclique STAB facet for all
homogeneous q in some interval (1 − ε₀(G), 1). It is the test of founder 39917 (t-082a71beaf thread).

**Test [proved, short; near1.py docstring].** Fix a rule f and a normalized facet w·x ≤ 1, and put ε = 1 − q and
D(ε) = 1 − Σ_v w_v p_v²/c. Then p_v = Σ_S ε^|S| (1−ε)^(n−|S|) [v ∈ f(V−S)] and 1/c = (1+ε)/(1−ε), so D is a power
series in ε whose coefficients through ε^j depend only on f on the sets V − S with |S| ≤ j.
- D(0) = 1 − w(f(V)). A facet that is not tight at I = f(V) has D > 0 near q = 1.
- Layer j: D_j = Base_j − 2 Σ_{|S|=j} w(I ∩ f(V−S)), where Base_j depends only on the layers < j. The script asserts
  this identity at every layer.
- Clique facets x(K) ≤ 1 hold for every rule at every q ([cited: ../NOTES.md §5]), so they are excluded.
- (C_max) holds near q = 1 on G iff, for every rule and every facet tight at f(V), the first nonzero D_j is positive.
  Rules only matter through f on V − S, |S| ≤ K. A cell whose D_0 = … = D_K all vanish is "undecided at K".

**Two modes, the same question.**
- `greedy`: a DFS over partial rules realised by a generic a > 0 (maximum cardinality, then largest a-weight), with
  exact simplex feasibility in Fractions, K = 3 raised up to 6 while cells are undecided.
- `all`: every deterministic maximum rule (any member of M(V − S) per set, no realisability), to order 4. Each layer is
  a separable exact minimum; D_3 is affine and D_4 concave in the layer-2 counts. Every minimum is rechecked by the
  direct series on one explicit minimizing rule.
- They agree [proved]: at fixed q the p of any maximum rule (randomized too) lies in the polytope whose vertices are the
  generic-a rules, and D is concave in p. There are finitely many generic-a rules, so one ε₀ serves them all.
  Conversely a deterministic rule with a negative leading coefficient is itself a counterexample.
  [computation] On the 3 207 searched n = 8 graphs the two modes give identical per-graph records.

**C₅ check (39917).** a = (100, 11, 102, 30, 40), f(V) = {0, 2}: the ε² coefficient is 4 in 39917's normalization
(w = 1, right side 2), and D/ε² = 3.989996042 at ε = 10⁻³. In `all` mode, C₅ has 5 tight (I, facet) cells, all
settled at order 2 (`results/near1_searched.log`; rerun with the regression below in `results/near1_c5.log`).
`--c5` also runs a regression for `complete_rule`, which turns an `all`-mode violation record into a full rule for the
direct recheck: on C₅ with f(V) each of the 5 maximum sets (4 of them not the first member of M(V)), the completed rule
keeps f(V) and its series through ε². (Before the fix to north-wren's review it filled f(V) with the first member; no
run had a violation record, so no result changed.)

**Results.** No violation and no undecided cell anywhere. Counts are graphs by the largest leading order over
(I, facet, rule); "0" means no nonclique facet is tight at any maximum independent set.

| graphs | count | by max leading order | (I, facet) cells by max order | CPU (`all`) |
|---|---:|---|---|---:|
| searched (attack C), n = 6 | 5 | {2: 3, 3: 2} | {1: 1, 2: 17, 3: 5} | 0.2 s |
| searched, n = 7 | 113 | {1: 22, 2: 27, 3: 64} | {1: 195, 2: 189, 3: 138} | 2.6 s |
| searched, n = 8 | 3 207 | {0: 2, 1: 897, 2: 1128, 3: 1058, 4: 122} | {1: 9814, 2: 5207, 3: 2678, 4: 310} | 169 s |
| imperfect α = 2, n = 8 | 107 | {2: 30, 3: 77} | {1: 126, 2: 860, 3: 334} | 9.6 s |
| imperfect α = 2, n = 9 | 778 | {2: 86, 3: 589, 4: 103} | {1: 1293, 2: 7819, 3: 4739, 4: 226} | 219 s |
| imperfect α = 2, n = 10 | 6 693 | {2: 218, 3: 4058, 4: 2417} | {1: 14499, 2: 88041, 3: 74782, 4: 8059} | 15 374 s |

The α = 2 graphs are the complements of the non-bipartite triangle-free graphs. The generator (augmentation plus
`graphs.py` canon) gives 410/107, 1897/778 and 12 172/6 693 (total/non-bipartite), matching OEIS A006785 and
A033995. `greedy` on the searched n = 8 graphs took 1 716 CPU-s (`results/near1_searched.log`, same counts). n = 10 ran
over four turns with `--resume` (max 141.5 CPU-s per graph), so `results/near1_alpha2_all.log` holds several runs; its
last summary line is computed from all 6 693 records of `results/near1_alpha2_n10_all.jsonl`, one JSON line per graph
with its leading-order counts, undecided cells and violations.

**Attack C's shrinking margins are a clique-facet effect** [exact computation, `results/near1_compare_n8.log` and
`results/near1_witness_910.log`].
On the 6 near-1 graphs of `exact_recheck_n8.jsonl`, the worst cmax_search rules at q = 999/1000 all have clique facets
(leading order 4 or 6, D ≈ 2e-12 to 3e-18; series = exact to 1e-18). In 200 random rules per graph, every tight
(rule, nonclique facet) pair has leading order ≤ 3 (at most near1's max order for that graph), D(999/1000) > 0, and
the series matches the exact value to 1e-18; this sampled bound is for nonclique facets only (tight clique facets reach
order 4, e.g. the 4-clique {1, 4, 6, 7} on some sampled rules of the first graph, and order 6 above). The q = 9/10 worst values of attack C
are clique facets as well (`--witness-910`: cmax_search's worst rule at q = 9/10, value in Fractions):
- n = 7, adj [80, 40, 104, 70, 97, 22, 29] (clique number 3): 49999228939539/50000000000000 = 0.99998457879078
  (1 − 1.542e-5) on the **triangle** {0, 4, 6};
- n = 8, adj [48, 48, 200, 196, 131, 67, 172, 92]: 4999999228939539/5000000000000000 = 0.9999998457879078
  (1 − 1.542e-7) on the **4-clique** {2, 3, 6, 7}.

**Conclusion [exact computation].** On every searched graph with n ≤ 8 and every imperfect α = 2 graph with n ≤ 10,
every maximum rule (randomized included) satisfies (C_max) on every facet for all homogeneous q in some interval
(1 − ε₀(G), 1). This says nothing about a uniform ε₀, about q away from 1, or about heterogeneous π near 1 (the
regime of clique blow-ups, ../NOTES.md §3).

Rerun: `python3 -B near1.py --c5 --witness-910`; `python3 -B near1.py --searched 6 7 8 --mode all --jobs 4 --out $TMPDIR/n1`;
`python3 -B near1.py --alpha2 8 9 10 --mode all --jobs 4 --cache $TMPDIR/tf --out $TMPDIR/n1` (n = 10 ≈ 4.3 CPU-h).

## Heterogeneous near π = 1 (t-26364b13f4)

`near1_het.py` (standard library; imports `near1.py`) extends the test above from homogeneous q to the curves
π_v = 1 − d_v ε^{r_v}, with integers d_v ≥ 1 and r_v ≥ 1 (the *direction* (d, r)). d = r = 1 is the homogeneous case.
These directions matter because a clique blow-up with unequal sizes s_v has 1 − π_v = (1 − q)^{s_v} (../NOTES.md §3).

**Setting.** Fix a deterministic maximum rule f, put I = f(V), and take a normalized nonclique STAB facet w·x ≤ 1 with
w(I) = 1 (a tight cell). Let D(ε) = 1 − Σ_v w_v p_v²/c_v, where 1/c_v = (1 + d_vε^{r_v})/(1 − d_vε^{r_v}) = 1 + 2d_vε^{r_v} + O(ε^{2r_v}).
The deleted set S has probability P(S) = ε^{r(S)} d^S Π_{u∉S}(1 − d_uε^{r_u}), with r(S) = Σ_{s∈S} r_s and d^S = Π_{s∈S} d_s.
So p_v = Σ_S P(S)[v ∈ f(V−S)]. "Layer j" means the sets S with r(S) = j.

**Weighted layer identity [proved].** D_j = Base_j − 2 Σ_{r(S)=j} d^S w(I ∩ f(V−S)), where Base_j depends only on
d, r, w and on f restricted to the layers < j.
*Proof.* A layer-j set S enters p_v as ε^j d^S [v ∈ f(V−S)]·(1 + O(ε)). In p_v²/c_v it reaches the ε^j coefficient
only through the cross term with the S = ∅ term [v ∈ I]·(1 + O(ε)), which gives 2 d^S [v ∈ I ∩ f(V−S)]. Every other
product containing it has order > j: its square, its products with the other sets S' ≠ ∅ (order ≥ j + 1), and the
O(ε) corrections of P(S) and of 1/c_v. Summing w_v over v gives the displayed term. All other ε^j terms come from
layers < j. ∎ At d = r = 1 this is near1.py's D_j = Base_j − 2 Σ_{|S|=j} w(I ∩ f(V−S)).
The script asserts the identity at every layer on every witness rule.

**What changes from the homogeneous case.**
- The layer-j term weights each S by d^S, and r(S) ≠ |S|. So near1's counts by |S| no longer suffice: the script
  carries a per-set contribution c_S(ε) for every S.
- A layer-j contribution enters only at orders ≥ j. So D_m is jointly affine in the layers with 2j > m (two of them
  multiply only at order ≥ j + j' > m), with slopes read from the fixed layers. The search fixes layer j at order
  m = 2j by enumerating its distinct contribution vectors on supp w, or minimizes it exactly by a DP at m = K. At each
  order it minimizes D_m separably over the pending sets: > 0 settles the branch, < 0 is a violation (rechecked by the
  direct series at an explicit rational ε), = 0 restricts each pending set to its argmins. K starts at 4 and is raised
  up to 8 while any cell is undecided.
- Orders inflate: r ≡ 2 is ε → ε², so leading orders double. Cells now settle at orders up to 8.
- The search covers every deterministic maximum rule, so it decides every maximum rule, randomized too. At fixed π the
  p of a randomized rule is a convex combination of deterministic ones, D is concave in p, and there are finitely many
  deterministic rules (as for near1's mode `all`).

**Checks [exact computation]** (`results/near1het_small.log`, `./run_near1_het.sh small`, ~15 s):
- C₅ regression, a = (100, 11, 102, 30, 40), d = r = 1: D coefficients ε⁰…ε⁴ are 0, 0, 2, −5, −2 by the layer series,
  the direct series and near1's `series_D`. In 39917's normalization (w = 1, right side 2) the ε² coefficient is 4.
- Selftest: the layer series equals the direct polynomial series through ε⁶ on 186 (graph, direction, rule, facet)
  samples.
- Reproduction at d = r = 1: near1's per-graph records (facets, clique_facets, I, settled, maxorder) are reproduced
  line for line on the searched graphs, 5/5 for n = 6 and 113/113 for n = 7.
- Every d ∈ {1,2}^V with r ≡ 1, and every r ∈ {1,2}^V with d ≡ 1, up to automorphisms (the all-ones direction is in
  both lists):

| graph | automorphisms | directions | cells (by max leading order) | undecided | violations |
|---|---:|---:|---|---:|---:|
| C₅ | 10 | 16 | 80 {2: 58, 3: 16, 4: 6} | 0 | 0 |
| C₇ | 14 | 36 | 252 {1: 189, 2: 63} | 0 | 0 |
| W₅ (`W6`) | 10 | 32 | 160 {2: 116, 3: 32, 4: 12} | 0 | 0 |
| C̄₇ (`A7`) | 14 | 36 | 252 {2: 182, 3: 56, 4: 14} | 0 | 0 |

**Runs [exact computation]** (`results/near1het_n8.log`; records `results/near1het_{searched,alpha2}_n8.jsonl`, one
line per graph). 50 random directions per graph, d ∈ {1..4}^V and r ∈ {1,2}^V, seeded by the task id.

| graphs | count | directions | tight cells (by max leading order) | directions by final K | undecided | violations | CPU |
|---|---:|---:|---|---|---:|---:|---:|
| searched, n = 8 | 3 207 | 160 350 | 900 450 {1: 297 941, 2: 306 365, 3: 142 643, 4: 86 811, 5: 44 147, 6: 20 515, 7: 1 673, 8: 355} | {4: 131 019, 5: 19 249, 6: 9 247, 7: 694, 8: 141} | 0 | 0 | 4 648 s |
| imperfect α = 2, n = 8 | 107 | 5 350 | 66 000 {1: 3 191, 2: 15 538, 3: 26 138, 4: 15 974, 5: 4 535, 6: 624} | {4: 3 716, 5: 1 382, 6: 252} | 0 | 0 | 876 s |

The searched run was resumed twice (the first run hit a turn timeout at 2 282 graphs; the jsonl is append-only under
`--resume`, and each graph appears once). The final summary lines are computed from all records. No cell needed more
than K = 8, and no cell hit the cap.

**Conclusion [exact computation, sampled directions].** For every direction run above, on C₅, C₇, W₅, C̄₇, the 3 207
searched n = 8 graphs and the 107 imperfect α = 2 graphs with n = 8, every maximum rule (randomized too) satisfies every
nonclique STAB facet for all ε in some interval (0, ε₀(G, d, r)); clique facets hold at every π ([cited: ../NOTES.md §5]).
Directions outside the samples (other d, r ≥ 3, irrational rates), α = 2 graphs with n ≥ 9, and a uniform ε₀ remain open.

Rerun: `./run_near1_het.sh small`; `./run_near1_het.sh n8 $TMPDIR/n1h 4` (~5 500 CPU-s, resumable).

## Open directions

1. **The rank facet of α = 2 graphs.** The slowest graphs (turns 3, 4 and 7) were α = 2 graphs whose only maximal facet
   support is V, through x(V) ≤ 2, and the hard q was 1/2, not q near 1. A proof of the clique value for that facet on graphs with triangle-free complement would cut
   the n = 9, 10 cost sharply; by the founder's note 40099 in the same thread α ≤ 2 alone cannot suffice.
2. **Near q = 1.** The worst values at 9/10 approach 1 as n grows (0.99846, 0.999985, 0.99999985 for n = 6, 7, 8). At n = 7, 8
   they are clique facets; on nonclique facets the exact ε-expansion test finds no violation near q = 1 on every searched n ≤ 8 graph
   and every imperfect α = 2 graph with n ≤ 10 ("Near q = 1" above). Heterogeneous π_v = 1 − d_vε^{r_v} near 1: no
   violation on 50 sampled directions per graph on the searched n = 8 and α = 2, n = 8 graphs, and on every
   d ∈ {1,2}^V or r ∈ {1,2}^V on C₅, C₇, W₅, C̄₇ ("Heterogeneous near π = 1" above). Open: all directions, α = 2 with
   n ≥ 9 for heterogeneous π, and a uniform ε₀.
3. **A certificate instead of a search.** The infeasibility pruning already rests on Farkas rows or HiGHS infeasibility; the
   bound pruning is float64 with tolerance 1e-9. Writing each pruned node's bound and each LP's dual ray in rationals would
   turn the n ≤ 8 result into a checkable certificate (larger output, slower).
