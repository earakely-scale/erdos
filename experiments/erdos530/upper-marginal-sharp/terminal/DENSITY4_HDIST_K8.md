# DENSITY4_HDIST_K8: $h_6$ on DENSITY4_RANDOM layouts at $k=8$ (Erdős #530, BOUND part P6κ)

[DENSITY4_HDIST_SEEDS](DENSITY4_HDIST_SEEDS.md) measured $h_6$ over every wheel pair at $k\le4$ and guessed, from two values of $k$, that the union-bound estimate $\sum_{j'\ne j}1/\sigma_{j'}$ of the $h_6\ge1$ fraction grows like $\ln k$. This note adds $k=8$ rows ($L=6$, layout seeds 1–5) and tests the guess. It concerns the random construction of [DENSITY4_RANDOM](DENSITY4_RANDOM.md) only. P6ε (t-56e864d51d, [DENSITY4_HFREE](DENSITY4_HFREE.md)) studies layout B, a different construction.

**Answer.**

- At $k=8$, $L=6$, seeds 1–5 (all chosen at $h=3$), the largest $h_6$ is **4**, against $k-1=7$. At $L=6$ it is 2 at $k=4$ and 1 at $k=2$ (DENSITY4_HDIST_SEEDS, seeds 2–5); at $L=8$, $k=4$, seed 4 DENSITY4_HDIST_SEEDS records one pair with $h_6=3=k-1$. The $h_6\ge1$ fraction is 0.036–0.063 per row, with a mean of 0.0474. [exact computation]
- The union-bound sum $\sum_{j'\ne j}1/\sigma_{j'}$ (mean over $j$, then over seeds) is 0.0127, 0.0247 and 0.0357 at $k=2,4,8$. Divided by $\ln k$ it is 0.0183, 0.0178 and 0.0172: nearly constant, slowly falling. The new rows **support $\ln k$ growth of the estimate** ([heuristic], three values of $k$). The reason is that the sorted slots are spread roughly evenly up to about $4S_{avg}$, so the sum is a harmonic sum; see §Trend.
- The measured fraction does **not** follow the estimate at $k=8$. On seeds 2, 4 and 5 it is 1.3–1.8 times the estimate, because several slots share a large factor (for example $123\mid615$ and $205\mid615$ in seed 5). A gcd-corrected estimate (Lemma 3 of the script, [heuristic]) explains the direction but overshoots on seeds 4 and 5. Seeds 1 and 3, with almost coprime slots, match within 0.4% and 2.4%.
- $S_{avg}/k\approx23$ on every row, for $k=2,4,8$. So "fraction $=O(k/S)$" amounts to "fraction $=O(1)$" in this construction. The measured fraction·$S_{avg}/k$ roughly doubles with each doubling of $k$ (seed means 0.31, 0.55, 1.10). No bound below $k-1$ on max $h_6$ and no $O(k/S)$ bound on the fraction is proved; both stay **[open]**. P6 is not closed.

Notation is DENSITY4_HDIST_SEEDS's. Pool $j$ has ruler $D_j$ with largest mark $S_j$ and slot $\sigma_j=2S_j+1$; for a wheel pair $\pi$ of pool $j$ with difference $\delta>0$, $h_6(\pi)=\#\{j'\ne j:\sigma_{j'}\mid\delta\}$ (DENSITY4_HDIST_SEEDS, Lemma 1).

## Choosing the layouts ([exact computation])

[density4_hdist_k8_choose.py](density4_hdist_k8_choose.py) applies DENSITY4_SEEDS's rule unchanged (`density4_seeds.classify` imported): for each seed it scans $h$ over `HH_GRID` and $P$ over `density4_seeds.grid(T)` (a factor $\sqrt2$ per step) and takes the first candidate that classifies as `pass` (initial loads below $T$, lex replay certified). Unlike `density4_seeds.row`, it does **not** run `density4_seeds.verify` (the replay over 7 orders) on the chosen layout, to keep within budget. Its logs list every candidate's classification: [density4_hdist_k8_choose.log](density4_hdist_k8_choose.log) for seeds 1, 2 (the default run, within the replay budget) and [density4_hdist_k8_choose_s345.log](density4_hdist_k8_choose_s345.log) for seeds 3–5 (an opt-in run outside the budget; see §Reproducing).

| seed | $h$ | grid index $j$ | $P$ | $S$ | $R$ | initial quads |
|---|---|---|---|---|---|---|
| 1 | 3 | 8 | 9216 | 310 | 30716955 | 88458 |
| 2 | 3 | 8 | 9216 | 361 | 36252869 | 88304 |
| 3 | 3 | 11 | 26066 | 306 | 71299233 | 80002 |
| 4 | 3 | 10 | 18432 | 350 | 60711605 | 82770 |
| 5 | 3 | 11 | 26066 | 307 | 72117297 | 80731 |

Every rejected candidate before the chosen one failed as `load` (an initial load of at least $T=36$). Each `classify` call takes 40–95 s on this host. That is why $k=16$ (twice as many pools, and a larger $P$ range) was not attempted: one $k=8$ seed already takes 9–15 min single-core. The cost of $k=16$ was not measured. Its rows remain [open].

## Results ([exact computation])

[density4_hdist_k8.py](density4_hdist_k8.py) reads the chosen lines, checks S and R of each chosen layout against the choose log (the `pass` classification is in that log and is not re-run), checks Lemma 1 **per pair** on every wheel pair (the divisibility count equals the count from `density4_hdist.decompose` with $\Delta\ge1$, $e=0$), then runs `density4_hdist_seeds.main` unchanged with its `ROWS`, `SEEDS` and `chosen_rows` monkeypatched to these rows. That also asserts the aggregate check (divisibility histogram = `pair_stats` histogram), $S$ and $R$ against the choose log, and the pair count $k\binom{6w}{2}$.

The log line "P, S, R match density4_seeds.log: True" is printed by `density4_hdist_seeds.main`. Because `chosen_rows` is monkeypatched, that comparison here is against density4_hdist_k8_choose.log. Each row has $k\binom{6w}{2}=156024$ wheel pairs ($w=33$). Lemma 1 holds per pair on all of them.

| seed | $P$ | max $h_6$ | $h_6$ histogram (0:1:2:3:4) | frac $h_6\ge1$ | $S_{avg}$ | frac·$S_{avg}/k$ | $\sum1/\sigma$ | gcd-corrected |
|---|---|---|---|---|---|---|---|---|
| 1 | 9216 | 2 | 150178 : 5782 : 64 : 0 : 0 | 0.037469 | 181.25 | 0.8489 | 0.037319 | 0.039348 |
| 2 | 9216 | 3 | 147858 : 7840 : 324 : 2 : 0 | 0.052338 | 196.50 | 1.2856 | 0.034160 | 0.056861 |
| 3 | 26066 | 2 | 150444 : 5471 : 109 : 0 : 0 | 0.035764 | 177.38 | 0.7929 | 0.034932 | 0.036846 |
| 4 | 18432 | 4 | 148526 : 6302 : 1070 : 124 : 2 | 0.048057 | 189.75 | 1.1398 | 0.036695 | 0.057117 |
| 5 | 26066 | 4 | 146150 : 4826 : 4642 : 404 : 2 | 0.063285 | 180.88 | 1.4308 | 0.035277 | 0.099224 |

The log also gives the split into same-position and two-position pairs, per-slot divisibility rates (observed rate times slot; near 1 for slots coprime to the rest, 2–8 for the slots with a shared factor), and witness pairs with $h_6\ge3$, each $j'$ checked directly.

**Lemma 3** (gcd effect; proved on paper, the lower bound asserted in the script). Take a two-position pair of pool $j$ at the same ruler label, so $\delta=\sigma_j\,|p-q|$. Then every $j'$ with $\sigma_{j'}\mid\sigma_j$ counts in $h_6$. *Proof:* $\sigma_{j'}\mid\sigma_j\mid\delta$; apply Lemma 1. ∎ This forces $h_6\ge1$ on all same-label pairs of pool 6 in seed 2 ($59\mid649$), and $h_6\ge2$ in seed 5 ($123,205\mid615$). The [heuristic] gcd-corrected estimate replaces $1/\sigma_{j'}$ on the share $\rho=(w-1)/(6w-1)$ of same-label pairs with $\gcd(\sigma_j,\sigma_{j'})/\sigma_{j'}$.

## Trend in $k$

| $k$ | rows | max $h_6$ ($L=6$) | mean frac | mean $S_{avg}$ | mean $\sum1/\sigma$ | $\sum1/\sigma\,/\ln k$ | frac$/\ln k$ |
|---|---|---|---|---|---|---|---|
| 2 | 4 | 1 | 0.013472 | 45.62 | 0.012702 | 0.01833 | 0.019436 |
| 4 | 4 | 2 | 0.024368 | 89.81 | 0.024667 | 0.01779 | 0.017578 |
| 8 | 5 | 4 | 0.047383 | 185.15 | 0.035677 | 0.01716 | 0.022786 |

($k=2,4$: DENSITY4_HDIST_SEEDS's seeds 2–5. $k=8$: seeds 1–5 here. The column $\sum1/\sigma/\ln k$ is computed from the logged means.)

[heuristic] Why $\ln k$: at every $k$ the largest marks $S_j$ are spread roughly evenly over $[\approx25,\approx2S_{avg}]$, with $S_{avg}\approx23k$. For example, seed 1's sorted slots are 49, 151, 195, 331, 463, 481, 617, 621, about $78i$ for the $i$-th smallest. If $\sigma_{(i)}\approx c\,i$ with $c\approx4S_{avg}/k\approx90$, independent of $k$, then $\sum_{j'}1/\sigma_{j'}\approx\frac1c\sum_{i\le k}\frac1i\approx(\ln k+\gamma)/c$, which is $\Theta(\ln k)$ and not $\Theta(1)$. The ratio to $\ln k$ drifts down slowly (0.0183 → 0.0172), as $(\ln k+\gamma)/\ln k$ predicts. The fraction itself grows faster at $k=8$ (frac/ln k 0.0194, 0.0176, 0.0228) because of shared slot factors (Lemma 3), which the plain union bound ignores. Three values of $k$ do not settle the rate.

## Claims

- [exact computation] The chosen layouts, the full $h_6$ histograms, max $h_6$, the fractions, $S_{avg}$ and both estimates in the tables (log). Lemma 1's divisibility count equals `density4_hdist.decompose`'s count ($\Delta\ge1$, $e=0$) on every one of the $5\times156024$ wheel pairs, which is the per-pair cross-check. The aggregate histogram check of `density4_hdist_seeds.main` also passes.
- [proved on paper] Lemma 3 (and Lemma 1 of DENSITY4_HDIST_SEEDS, used unchanged).
- [heuristic] $\ln k$ growth of $\sum1/\sigma$, the gcd-corrected estimate, and the trend reading.
- [open] Any bound on max $h_6$ below $k-1$ at general $k$; an $O(k/S)$ bound on the fraction; and the $k=16$ rows (not run; cost estimated, not measured).
- The layout choice skips `density4_seeds.verify` (the 7-order replay), so these layouts are chosen by DENSITY4_SEEDS's first-`pass` rule but **not** replay-verified the way density4_seeds.log's rows are. $h_6$ is a property of the layout and does not depend on that replay.

## Reproducing

The replay is split to fit the task's 20-min budget, using its measured-cost fallback. Seeds 1 and 2 pass at grid index 8 (9 `classify` calls each). Seeds 3–5 need 11–12 calls, about 23 min for the slowest seed alone, so they are **outside the budget**: their layouts come from a committed opt-in run, and only their cost is reported here.

In-budget replay, in order (step 2 reads both choose logs):

1. `python3 -IB density4_hdist_k8_choose.py > density4_hdist_k8_choose.log` (seeds 1, 2; one worker per seed). sha256 `20da5d44a49fccda…`.
2. `python3 -IB density4_hdist_k8.py > density4_hdist_k8.log` (all 5 seeds, from both choose logs; stdlib only; imports `density4_hdist`, `density4_hdist_seeds` and `density4_random` unchanged). sha256 `8027a2d3f712e7f9…`.

Outside the budget (opt-in): `python3 -IB density4_hdist_k8_choose.py 3 4 5 > density4_hdist_k8_choose_s345.log`, sha256 `232e9ec77be9b679…`. Its lines are identical to the seed 3–5 lines of the first submission's single choose log (sha `3068ef88…`), which was run twice and matched byte for byte (about 23 min with 4 workers alone, 24:45 while sharing the host with step 2). Step 2 asserts $S$ and $R$ of each seed 3–5 layout against this log. A reviewer can check the seed 3–5 rows' counts within the budget, but not their layout choice.

Measured on a shared 4-core host at load ≈ 10 (`/usr/bin/time -v`, each step pinned with `taskset` to 2 CPUs, the reviewer's core count):
- step 1: 9 min 51 s wall, peak RSS 160 MB per worker (2 workers).
- step 2: 9 min 15 s wall, peak RSS 18.8 MB. A reviewer measured 4:28 (21 MB) for the same step on an idle 2-CPU host.
- end to end: **19 min 6 s**, peak memory about 0.33 GB (two 160 MB workers), within the 20-min, 4-GB budget.

Both logs matched the committed ones byte for byte. Step 2's log differs from the first submission's (`1b5d6d26…`) only in its header line, which now names both choose logs.
