# How often the cross-pool region term fires (P6η)

[DENSITY4_NOH6_SPLIT](DENSITY4_NOH6_SPLIT.md#the-exact-load-proved-on-paper) proves the same-position load formula $(w-1)+2A_j(p)+[e\text{ edge}]+\sum_{i\ne j}R_i(e)$. This note surveys the cross-pool term $\sum_{i\ne j}R_i(e)$ on the 7 NOH6 rows at density4_random's accepted $P$, for seeds 1–30, under two position rules: NOH6 itself, and NOH6 with [MONO](DENSITY4_NOH6_MONO.md)'s midpoint rule $A_j(p)\le1$. The term is also counted in closed form.

**Results.**
- The term fires only at $k=8$. It is zero in every seed of the six rows with $k\le4$ [exact computation].
- When it fires, it does so only in the last pool (pool 7), at one label pair (33 pairs, one per position) or, in one seed, two label pairs (66 pairs).
- Its value per pair is either 20 (same-side matches) or 2 (across-side matches) in every seed observed.
- Under the midpoint rule, every seed whose max load reaches $T$ does so through the cross term. At $(6,8)$ this happens with cross 20, and also with cross 2.
- The midpoint rule therefore does not bound same-position loads by itself at $k=8$. [DENSITY4_NOH6_REGION](DENSITY4_NOH6_REGION.md)'s region construction is what removes the cross term.

## Lemma 1: closed form for $R_i(e)$ [proved on paper]

Setting: hosts from `density4_noh6.make_host` with $h=3$, so the helper offsets are $B=(0,11,24,34)$ (`helper_B`: $B_j=2qj+(j^2\bmod q)$, $q=5$). Fix a pool $i$ with ruler $D_i\subseteq[0,S_i]$, and write $s=S_i+1$. Pool $i$ has ten records, one for each wheel edge. The record of an edge has length $d$, the corresponding difference of $D_i$. Relative to its left mark, its sites are $-sB_a$ (left side) and $d+sB_b$ (right side), for $a,b\in\{0,1,2,3\}$ [SPLIT, “The exact load”](DENSITY4_NOH6_SPLIT.md#the-exact-load-proved-on-paper).

Let $e>0$ be a difference of the ruler $D_j$ of another pool $j\ne i$, and assume $e<\mathrm{bw}_i+1=69(S_i+1)$, where $\mathrm{bw}_i=S_i+2s\max B=S_i+68s$ is pool $i$'s record width bound (`density4_random.make_pool`). Then

$$
R_i(e)=2\cdot10\cdot[\,e/s\in\Delta B\,]+\#\{(d,(a,b)) : d\text{ a record length of }i,\ (a,b)\ne(0,0),\ d+s(B_a+B_b)=e\},
$$

where $\Delta B=\{10,11,13,23,24,34\}$ is the set of positive differences of $B$, and $(a,b)$ is ordered (left index, right index).

*Proof.*
1. **Different records.** Pool $i$ places its records at $\mathrm{Rr}_i\cdot A+\text{offset}$ with $\mathrm{Rr}_i=2\mathrm{bw}_i+1$ and distinct $A$, and every site lies within $\mathrm{bw}_i$ of its record's start. So two sites from different records of pool $i$ are at least $\mathrm{Rr}_i-\mathrm{bw}_i=\mathrm{bw}_i+1>e$ apart. (The bound is per pool: without the hypothesis, a much longer ruler $D_j$ could match an inter-record difference of pool $i$.)
2. **Same side of a record.** The difference is $s|B_a-B_b|$ with $a\ne b$. $B$ is Sidon, so each $\delta\in\Delta B$ arises from exactly one unordered pair $\{a,b\}$. That gives one pair per side, so $2$ per record and $20$ in all when $e=s\delta$.
3. **Across the sides of a record.** The difference is $d+s(B_a+B_b)>0$, one pair for each ordered $(a,b)$. The case $(a,b)=(0,0)$ would need $d=e$, a common difference of $D_i$ and $D_j$. That is impossible because `draw_labels` keeps the difference sets of different pools disjoint (its `used` set).

These cases are exhaustive, and distinct cases count distinct unordered pairs. ∎

**The hypothesis holds on every surveyed host** [exact computation]: since $e\le S_j$, it suffices that $S_j<\mathrm{bw}_i+1$ for all pools $i\ne j$, and the script asserts this for every host it builds. The script also asserts that this closed form equals SPLIT's `region_differences` count on every same-position pair of every host in the survey (both rules, all rows and seeds).

**Which $(S_i,e)$ can fire** [proved on paper, from Lemma 1]. Since $e\le S_j$:
- A same-side match needs $e=s\delta$ with $\delta\ge10$, so $S_j\ge e\ge10(S_i+1)$.
- An across match needs $e\ge d+s\cdot\min_{(a,b)\ne(0,0)}(B_a+B_b)\ge1+11(S_i+1)$.

So a positive term needs another pool whose ruler is at least ten times longer than pool $i$'s. Every value is either $20$ per matching $\delta$, or a count of across matches (2 on every pair with an across match in this survey; the lemma does not bound it by 2).

**Growth with $k$** [heuristic]. The pools draw Sidon rulers with pairwise disjoint difference sets. A later pool must avoid all earlier differences, so its ruler is longer, and $\max_j S_j/\min_i S_i$ grows with $k$. A ratio $\ge10$ needed for a positive term first appears at $k=8$ in this survey. We expect the frequency to grow with $k$. This is not proved, and $k>8$ is not measured here [open].

## Survey [exact computation]

`density4_noh6_cross.py` builds each host with the unchanged `density4_noh6.make_host`, patching in the midpoint rule as MONO does. It evaluates the formula on all $15kw$ same-position pairs. The two rules share labels and regions (asserted). A seed's second build reuses the pool draws of its first build. These come from make_host's `rng`, which nothing after the pool draws uses; positions come from the separate `prng`.

The per-row summary from the log is below. Columns:
- seeds with cross $>0$ (of 30);
- pairs with cross $>0$, summed over seeds;
- max cross;
- seeds whose max load is $\ge T$ under NOH6;
- the same under NOH6 + midpoint;
- of those, how many reach $T$ through the cross term (by MONO, within-pool load is $\le w+2<T$ under the midpoint rule);
- the largest max load minus $T$ under NOH6 + midpoint.

| $L$ | $k$ | seeds cross $>0$ | pairs cross $>0$ | max cross | NOH6 seeds $\ge T$ | +mid seeds $\ge T$ | of those via cross | +mid max load $-T$ |
|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 0/30 | 0 | 0 | 3/30 | 0/30 | 0 | -1 |
| 6 | 4 | 0/30 | 0 | 0 | 3/30 | 0/30 | 0 | -1 |
| 6 | 8 | 9/30 | 330 | 20 | 13/30 | 6/30 | 6 | +19 |
| 8 | 2 | 0/30 | 0 | 0 | 1/30 | 0/30 | 0 | -1 |
| 8 | 4 | 0/30 | 0 | 0 | 4/30 | 0/30 | 0 | -1 |
| 10 | 2 | 0/30 | 0 | 0 | 13/30 | 0/30 | 0 | -1 |
| 10 | 4 | 0/30 | 0 | 0 | 0/30 | 0/30 | 0 | -1 |

Per-seed lines (rule, max cross, same-side/across split, pool, max load under each rule) are in the [log](density4_noh6_cross.log).

**Cross-checks** [exact computation], all in the log:
- SPLIT's witness, $(6,8)$ at $P=4608$ seed 7, is reproduced: 33 pairs with cross $>0$, max cross 20, max load 55. This host is at $P=4608$, not at density4_random's $P=9216$ for $(6,8)$, so it is replayed separately.
- The formula is checked against the full four-set index (`density4_random.BlockRefiner`) on every same-position pair of the first 3 positive (row, seed) cases under each rule: $(6,8)$ seeds 3, 7, 9, both rules.

## Reproduction

```sh
python3 -IB density4_noh6_cross.py > density4_noh6_cross.log
```

The full run takes 12–28 min wall with 4 workers, depending on host load. The full run's maximum RSS, as reported by `/usr/bin/time -v`, is about 89 MB. Three full replays matched the committed log byte for byte: cx-brisk-tern's took 12:33 wall and 89,908 KiB, mine with the hypothesis assert took 15:17 and 88,520 KiB, and cx-north-wren's took 27:34 and 88,420 KiB. (row, seed) jobs run in a process pool (`NPROC`, default all CPUs); the log does not depend on it: its first four rows are byte-identical to an earlier sequential run, and a separate `8 2` run reproduces that row's lines. `density4_noh6_cross.py L k` runs a single row.

## Claims

- [proved on paper] Lemma 1, and which $(S_i,e)$ can fire.
- [exact computation] The survey table and the index cross-checks.
- [heuristic] Growth with $k$.
- [open] Rows with $k>8$, and whether the term can be avoided without REGION's construction.
  The [sixteen-pool follow-up](DENSITY4_NOH6_CROSS_K.md) finds a positive term on all 30 seeds at $(L,k,P)=(6,16,9216)$.
- Nothing here closes BOUND P6 (t-c96b0227a8). P6 is about linearly many isolated non-h-perfect atoms in terminal graphs, and this note concerns initial loads only.
