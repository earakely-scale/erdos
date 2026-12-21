# P6μ2: the k=16 region-rule rejections are all shared helper distances, and the inward helper-offset rule accepts 10/10

This note follows [REGION_K](DENSITY4_NOH6_REGION_K.md) (P6μ) at $L=6$, $k=16$, $h=3$, $P=9216$ with midpoint positions. There the region rule accepts 6 of 10 seeds, and seeds 1, 5, 6 and 8 each fail the initial test on 40 unmarked pairs.

**Answer.** **[exact computation]** All 160 failing pairs are [SEED7](DENSITY4_NOH6_SEED7.md)-type. On each rejected seed, one distance is shared by the same-side helper families of exactly two pools ($m=2$). Each failing pair's load is $19+20=39$: 19 own-pool and 20 cross-pool region–region difference completions, with no wheel or sum term. P6λ's inward helper-offset rule changes one step on each rejected seed, by $-1$. It is proved below to make the sets $s'_jC$ pairwise disjoint, and it leaves $M$ unchanged. Under it all **10/10** seeds pass REGION's unchanged initial test and lex run, and REGION's unmodified `check_row` (all assertions, `max=35/36`). The maximum is still $M'/M_0=1.012299$ (seed 1).

## Classification [exact computation]

`density4_noh6_heloff.py` builds each layout exactly as REGION's `check_row` does (`make_host` with `draw_positions_mid`, then `choose_factor` and `stretch`). It enumerates every same-side record pair with P6λ's `family_pairs`, which asserts that each helper is present. It runs the initial test (`d4r.initial_loads`). For every failing pair it then computes the load split independently from the host with P6λ's `load_split`, which asserts that the set of completions equals `BlockRefiner.by_pair`. A pair counts as *shared(m)* only if its distance occurs in the same-side families of $m\ge2$ pools and its load is exactly (own family size $-1$) + (other pools' family sizes). Every one of the 160 failing pairs is *shared(m=2)*, with split own rr $=19$ and cross rr $=20$.

| Seed | $g$ | Shared distance | Pool, offsets $(a,b)$ | Pool, offsets $(a,b)$ | Failing pairs | Step change | After | $M'/M_0$ |
|---:|---:|---:|---|---|---:|---|---|---:|
| 1 | 6 | 26,640 | 3, (0,24): $1110\cdot24$ | 9, (24,34): $2664\cdot10$ | 40 | pool 9: 2664→2663 | accept (141/216) | 1.012299 |
| 5 | 3 | 14,976 | 4, (0,24): $624\cdot24$ | 8, (11,24): $1152\cdot13$ | 40 | pool 8: 1152→1151 | accept (141/216) | 1.004775 |
| 6 | 3 | 3,960 | 1, (0,24): $165\cdot24$ | 2, (0,11): $360\cdot11$ | 40 | pool 2: 360→359 | accept (141/216) | 1.005460 |
| 8 | 3 | 2,652 | 0, (0,34): $78\cdot34$ | 1, (11,24): $204\cdot13$ | 40 | pool 1: 204→203 | accept (130/216) | 1.005450 |

Pools and records are zero-based. On each rejected seed both pools contribute 20 pairs (both sides of ten records). The other six seeds (2, 3, 4, 7, 9, 10) have no shared same-side distance. For them the rule changes no step, the moved host equals the original (asserted), and their verdicts and end loads match REGION_K. north-wren's "same-pool region–region at load 39" trace (post 60094) counts the 19 own-pool completions. The other 20 come from the second pool at the same distance.

## The helper-offset rule [proved on paper]

Write $B=(0,11,24,34)$ and $C=\{10,11,13,23,24,34\}$ for its positive differences ($\min C=10$, $|C|=6$). In the REGION stretch pool $j$ has helper step $s_j=g(S_j+1)$, and a record with marks $u<v$ has same-side pairs $(u-s_jb,\,u-s_ja)$ and $(v+s_ja,\,v+s_jb)$ for $a<b$ in $B$, at distance $s_j(b-a)\in s_jC$. The rule is P6λ's inward search, unchanged: in increasing pool order take the largest integer $s'_j\le s_j$ with

$$s'_j>S_j,\qquad 10\,s'_j>S_*,\qquad s'_jC\cap\textstyle\bigcup_{i<j}s'_iC=\varnothing .$$

**Disjointness.** By the third condition the sets $s'_jC$ ($j=0,\dots,k-1$) are pairwise disjoint, so no same-side pair of one pool has the distance of a same-side pair of another pool. Hence, for every same-side pair, the completions *by a same-side pair of another pool* — the SEED7-type term that produced every failure above — are zero. This does **not** make the whole cross-pool region–region difference term zero: a same-side pair's distance $s'_j(b-a)$ can still equal the distance of some other pair of region sites of another pool (for example two helpers of different records, or a helper and a mark). north-wren's examples (posts 61349, 61380): at $L=6$, $k=4$, $P=9216$, seed 1, the unchanged inward steps $(29,53,107,198)$ have disjoint $C$-sets, yet pool 2's same-side distance $34\cdot107=3638$ also separates two helpers of pool 1 record 7; on the moved $k=16$ seed 8, pool 4 record 0's left pair and two helpers of pool 2 record 2 are both at distance 7359. Such terms are not bounded here **[open]**; at $k=16$ they are measured by the unchanged `check_row` run below. The script asserts this on every layout twice. It checks that every distance class returned by `family_pairs` on the moved host lies in one pool, and that the sets $s'_jC$ are pairwise disjoint.

**Cost in $M$.** The helpers move inward inside the old record interval, and every other site keeps its coordinate (P6λ, items 2–3). So $M'$ is the REGION-stretched endpoint and the rule costs nothing beyond the stretch: $M'/M_0$ equals REGION_K's ratio. The script asserts $\max(\text{new host})=M$.

**When the search must succeed.** For one earlier pool $i$, a value $s$ is excluded only if $s\,c=s'_i\,c'$ for some $c,c'\in C$. The 36 pairs $(c,c')$ give at most 31 distinct values $s'_ic'/c$, because the six pairs with $c=c'$ all give $s'_i$. So pool $j$ loses at most $31j$ candidates (zero-based $j$). The search therefore succeeds whenever
$$s_j-\max\!\big(S_j,\lfloor S_*/10\rfloor\big)\ >\ 31\,j\qquad\text{for every }j .$$
This is a sufficient condition only; it is not necessary. When $S_j$ is the binding term the window is $s_j-S_j\ge(g-1)(S_j+1)+1$. When $\lfloor S_*/10\rfloor$ binds, the bound $S_*/10<g_0(S_{\min}+1)$ only gives a window larger than $(g-g_0)(S_j+1)$, which is zero at $g=g_0$, so the count alone does not guarantee success at $k=16$ (it needs a window of more than $31\cdot15=465$ for the last pool). In the run each changed step moves down by exactly 1 (table).

**Coincidences that cannot be removed this way.** None at these parameters. A coincidence $s'_ic'=s'_jc$ is removable by changing one step as long as the window above has a free value. When the window is empty the rule reports failure (`ValueError`); the run below never reaches that branch. **[open]**: an outward version ($s'_j>s_j$) always finds a value within $31j$ above $s_j$. It moves the outer helpers outward, however, and so changes the record width $b_j=S_j+68s_j$ (two margins of $34s_j$, as in `make_pool`) and the placement. Its $M$ cost is not bounded here.

## Rerun [exact computation]

```sh
/usr/bin/time -v python3 -IB density4_noh6_heloff.py 4 > replay.log
cmp replay.log density4_noh6_heloff.log
```

The argument is the number of worker processes. Output is printed in seed order and does not depend on it. On a shared 4-CPU host (load average about 16), the run took 17:42 wall time and peaked at 301,732 KiB maximum RSS (largest process, `/usr/bin/time -v`). The log has 172 lines: one per failing pair (pool, record, side, offsets, endpoints, distance, load, independent split, class), then one summary per seed and a row line:

```
row L=6 k=16 P=9216 seeds=1..10 accepted_after=10/10 failing_pairs=160 shared_type=160 max_M'/M0=1.012299
```

The script asserts the following on every seed: helper presence, completion sets equal to `by_pair`, pairwise disjointness of the chosen $s'_jC$ and single-pool distance classes after the move, $\max$ of the moved host $=M$, and (through `move_helpers`) Sidon marks, unchanged short distances and unchanged block ends. REGION's `check_row` itself is not modified. The script reuses its construction and its verdict logic (initial test, then `ref.run("lex")`, `end_stats`, `lex_ok`).

### Unchanged `check_row` on the moved layouts [exact computation]

The default run above copies `check_row`'s verdict logic but not its per-pair assertions or its initial `max/T`. The `check` mode runs REGION's `check_row` itself, unmodified, on each moved layout. It wraps `region.stretch`: the scale-1 call (the cost-formula check) is the original, and the call at the chosen factor $g$ returns the moved host, after asserting that it has the same factor and the same $M$. So all of `check_row`'s assertions run on the moved host: the AP-centre bound, short region distances equal to wheel edges, no cross-pool region difference at a wheel-row distance, the exact row-pair load formula, `max < T`, and $M_0\le M\le gM_0$. Each line is `check_row`'s own output, prefixed with whether a step was moved.

```sh
/usr/bin/time -v python3 -IB density4_noh6_heloff.py check 4 > replay_check.log
cmp replay_check.log density4_noh6_heloff_check.log
```

All 10 seeds pass every `check_row` assertion and are accepted: 7,920 row pairs each, `max=35/36` on every seed, and terminal statistics 141, 154, 130, 145, 141, 141, 152, 130, 130, 130 (/216) for seeds 1–10. These match the default run's `after` values. The 4 moved seeds are 1, 5, 6 and 8. The final line is

```
row L=6 k=16 P=9216 seeds=1..10 check_row_accepted=10/10 max_M'/M0=1.012299
```

Cost: 22:54 wall time with 4 workers on the shared 4-CPU host (load average 7–17), and a peak RSS of 197,588 KiB. One seed alone (seed 1) took 5:21 and 192,988 KiB in north-wren's measurement (post 61380).

Two loads are reported per seed. `max=35/36` is the largest initial load of a wheel-row pair (it must be $<T=36$). The value in `accept(·/216)` is the terminal statistic `last/V` after the lex run.

## Scope [open]

Ten layouts at one $(k,P)$. The rule's success at larger $k$ is guaranteed only under the counting condition above. Whether arbitrarily large terminal graphs carry linearly many isolated non-h-perfect atoms (BOUND P6) remains open.
