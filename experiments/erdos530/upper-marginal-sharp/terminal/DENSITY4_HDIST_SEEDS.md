# DENSITY4_HDIST_SEEDS: does the $h_6$ concentration hold over layout seeds 2–5? (Erdős #530, BOUND part P6z)

[DENSITY4_HDIST](DENSITY4_HDIST.md) measured $H(\pi)=h_1+6h_6$ over every wheel pair of DENSITY4_RANDOM's layouts, for layout seed 1 only. It left [open] whether the distribution concentrates for every seed and $k$, for example $h_6\le2$ with an $h_6\ge1$ fraction of $O(k/S)$. This note measures $h_6$ exactly on the layouts that [DENSITY4_SEEDS](DENSITY4_SEEDS.md) chose for seeds 2–5. It also proves a characterisation of $h_6$ (Lemma 1) and uses it to explain the results.

**Answer.**
- **[exact computation]** $h_6\le2$ fails over the seeds. Layout $L=8$, $k=4$, seed 4 has exactly one wheel pair with $h_6=3=k-1$, the trivial maximum. In the other 15 rows $\max h_6$ is 1 at $k=2$ and 2 at $k=4$.
- **[exact computation]** The $h_6\ge1$ fraction is $0.0119$–$0.0153$ at $k=2$ and $0.0238$–$0.0308$ at $k=4$. The ratio fraction$\cdot S_{\rm avg}/k$ is $0.27$–$0.34$ at $k=2$ and $0.53$–$0.72$ at $k=4$. On these rows it roughly doubles from $k=2$ to $k=4$ and is not flat.
- **[proved on paper]** $h_6(\pi)$ is exactly the number of other pools whose slot divides $\delta$ (Lemma 1). No bound on $h_6$ below $k-1$ follows from the slots being distinct (Remark 2).
- **[open]** Whether $\max h_6$ stays below $k-1$, and whether the $h_6\ge1$ fraction is $O(k/S)$ as $k$ grows, for this random construction.

Notation is DENSITY4_HDIST's. Pool $j$ has ruler $D_j$ with largest mark $S_j$ and slot $\sigma_j=2S_j+1$. For a wheel pair $\pi$ of pool $j$ with difference $\delta>0$, and for each $j'\ne j$, write $\delta=\sigma_{j'}\Delta_{j'}+e_{j'}$ with $|e_{j'}|\le S_{j'}$. Then $h_6(\pi)=\#\{j'\ne j:\Delta_{j'}\ge1,\ e_{j'}=0\}$.

## Lemma 1 ([proved on paper]; checked by aggregate histograms)

For a wheel pair of pool $j$ with $\delta>0$: $h_6(\pi)=\#\{j'\ne j:\ \sigma_{j'}\mid\delta\}$.

*Proof.* $e_{j'}$ is the representative of $\delta$ mod $\sigma_{j'}$ in $[-S_{j'},S_{j'}]$. This interval holds exactly $\sigma_{j'}$ consecutive integers, so $e_{j'}=0$ iff $\sigma_{j'}\mid\delta$. If $e_{j'}=0$ then $\Delta_{j'}=\delta/\sigma_{j'}\ge1$, since $\delta>0$. So the condition $\Delta_{j'}\ge1$ is automatic, and the $\Delta=0$ events never involve $m=6$. ∎

Consequences ([proved on paper]):
- (a) $h_6\le k-1$.
- (b) A same-position pair has $\delta=d'-d\le S_j<\sigma_j$, so its $h_6$ counts only pools with $\sigma_{j'}\le S_j$, that is, pools whose slot is at most about half of $\sigma_j$. For example, at $L=6$, $k=2$, seed 2, $\sigma_0=61>S_1=60$, so no same-position pair has $h_6\ge1$, and the log shows 0.
- (c) If $h_6(\pi)\ge r$ through a set $J$ of pools, then $\operatorname{lcm}(\sigma_{j'}:j'\in J)\mid\delta$.

The script checks Lemma 1 a second way. It counts $\#\{j'\ne j:\sigma_{j'}\mid v-u\}$ directly over every pair of wheel sites $u<v$ of every pool, and asserts that this histogram equals the $h_6$ histogram from `density4_hdist.pair_stats` in all 16 rows. This is an aggregate check: equal histograms do not by themselves prove equality pair by pair.

**Remark 2 ([proved on paper]): distinct slots alone do not bound $h_6$.** Take any $N$ with at least $k$ odd divisors $\ge3$, and let the slots be $k$ of those divisors. Suppose pool $j$ has two positions at gap $g=N/\sigma_j$. Then the pair of same-label sites at that gap has $\delta=N$, so $h_6=k-1$ by Lemma 1. So any bound on $h_6$ below $k-1$ needs more than distinctness of the slots: for example the randomness of the rulers and positions, or a deterministic bound on pair differences below the lcm of the other slots. The script does not produce such a bound, and this note does not prove one.

## Method ([exact computation])

[density4_hdist_seeds.py](density4_hdist_seeds.py) imports `density4_hdist`, `density4_random` and `density4_seeds` unchanged. It covers the rows $(L,k)=(6,2),(6,4),(8,2)$ and also $(8,4)$, which is cheap, with layout seeds 2–5. For each row it reads $(h,P,S,R)$ from density4_seeds.log's `chosen:` line and rebuilds the layout with `make_host(L,'ordinary',k,3,P,seed)`. It then asserts $h=3$ and that $S$ and $R$ match the log. $L=6$, $k=8$ is not run: density4_seeds.log has no seed rows for $k=8$, so there is no chosen $P$ to use.

Every wheel pair is enumerated by `pair_stats` (asserted count $k\binom{6w}{2}$). The script reports the $h_6$ histogram for all, same-position and two-position pairs; $\max h_6$; the $h_6\ge1$ fraction; $S_{\rm avg}=\frac1k\sum_jS_j$; and the slots with their pairwise gcds. It prints every pair with $h_6\ge3$ and, for each $j'$ involved, checks $\sigma_{j'}\mid\delta$, $\Delta_{j'}\ge1$ and $\mathrm{ww}_{j'}(\delta)=6N_{j'}(\Delta)$ by direct count. No row has a $\Delta=0$ incidence.

## Results ([exact computation])

| $L$ | $k$ | seed | $P$ | slots | max $h_6$ | # $h_6=2$ | frac. $h_6\ge1$ | $S_{\rm avg}$ | frac$\cdot S_{\rm avg}/k$ | $\overline{\sum1/\sigma}$ [heuristic] |
|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 2 | 3258 | 61, 121 | 1 | 0 | 0.012203 | 45.00 | 0.2746 | 0.012329 |
| 6 | 2 | 3 | 3258 | 61, 127 | 1 | 0 | 0.012870 | 46.50 | 0.2992 | 0.012134 |
| 6 | 2 | 4 | 4608 | 63, 123 | 1 | 0 | 0.014946 | 46.00 | 0.3438 | 0.012002 |
| 6 | 2 | 5 | 9216 | 47, 135 | 1 | 0 | 0.013870 | 45.00 | 0.3121 | 0.014342 |
| 6 | 4 | 2 | 18432 | 61, 107, 215, 333 | 2 | 13 | 0.024060 | 89.00 | 0.5353 | 0.025045 |
| 6 | 4 | 3 | 3258 | 53, 131, 235, 301 | 2 | 5 | 0.024355 | 89.50 | 0.5449 | 0.025559 |
| 6 | 4 | 4 | 6516 | 59, 123, 233, 305 | 2 | 13 | 0.023830 | 89.50 | 0.5332 | 0.024487 |
| 6 | 4 | 5 | 9216 | 63, 127, 215, 329 | 2 | 28 | 0.025227 | 91.25 | 0.5755 | 0.023578 |
| 8 | 2 | 2 | 23170 | 61, 127 | 1 | 0 | 0.011880 | 46.50 | 0.2762 | 0.012134 |
| 8 | 2 | 3 | 5792 | 47, 119 | 1 | 0 | 0.015323 | 41.00 | 0.3141 | 0.014840 |
| 8 | 2 | 4 | 5792 | 57, 143 | 1 | 0 | 0.012014 | 49.50 | 0.2974 | 0.012268 |
| 8 | 2 | 5 | 23170 | 63, 111 | 1 | 0 | 0.014485 | 43.00 | 0.3114 | 0.012441 |
| 8 | 4 | 2 | 32768 | 45, 157, 229, 335 | 2 | 102 | 0.030332 | 95.25 | 0.7223 | 0.026958 |
| 8 | 4 | 3 | 11585 | 63, 123, 215, 339 | 2 | 113 | 0.027962 | 92.00 | 0.6431 | 0.023703 |
| 8 | 4 | 4 | 23170 | 63, 107, 213, 363 | **3** | 105 | 0.030811 | 92.75 | 0.7144 | 0.024501 |
| 8 | 4 | 5 | 32768 | 53, 117, 229, 329 | 2 | 40 | 0.025878 | 90.50 | 0.5855 | 0.026116 |

- **The $h_6=3$ pair.** It is in pool 3 of $L=8$, $k=4$, seed 4: sites $(1290081260,1291038482)$, $\delta=957222=363\cdot2637-9$. Its slots are $63=3^2\cdot7$, $107$ (prime) and $213=3\cdot71$, with $\operatorname{lcm}=478611$ and $\delta=2\cdot478611$, as Lemma 1(c) requires. The realised loads at this $\delta$ are all 0 ($N_{j'}(\Delta)=0$ for each $j'$). $h_6$ is the model quantity in DENSITY4_TAIL Lemma 3, where the other pools' positions are random, so it counts regardless.
- **Comparison with seed 1** (DENSITY4_HDIST, P6a's coarse-grid $P$): the fractions there were $0.0134$ ($L=6$, $k=2$), $0.0296$ ($L=6$, $k=4$) and $0.0158$ ($L=8$, $k=2$). Seeds 2–5 fall in $0.0122$–$0.0149$, $0.0238$–$0.0252$ and $0.0119$–$0.0153$. Seed 1's $L=6$, $k=4$ value lies above the seed 2–5 range. It used $P=9216$, the same $P$ as seed 5 in that row ($0.025227$), so at equal $P$ the seed alone moves the fraction from $0.0252$ to $0.0296$.
- **[heuristic] What sets the fraction.** By Lemma 1, a pair has $h_6\ge1$ iff some other pool's slot divides $\delta$. If $\delta$ behaved like a uniform residue, the union bound would give $\Pr[h_6\ge1]\lesssim\sum_{j'\ne j}1/\sigma_{j'}$. The last column averages this over $j$. Measured/estimate lies in $0.95$–$1.26$ on all 16 rows. The smallest slot (45–63 here) does not grow from $k=2$ to $k=4$, while $S_{\rm avg}$ roughly doubles, so the ratio fraction$\cdot S_{\rm avg}/k$ is driven by the small pools. If the $S_j$ kept spreading roughly linearly in the pool rank, as in the $k=4$ rows ($S_j\approx 22$–$31$, $53$–$78$, $106$–$117$, $150$–$181$), $\sum1/\sigma_{j'}$ would grow like $\ln k$. That is a guess from two values of $k$, not a measurement of the trend.

## Claims

- [exact computation] The $h_6$ histograms, max $h_6$, $h_6\ge1$ fractions, $S_{\rm avg}$ and the ratio for the 16 rows above; the single $h_6=3$ pair with its direct per-pool checks; Lemma 1 checked in every row by equality of aggregate histograms over all wheel pairs (not per pair).
- [proved on paper] Lemma 1 and consequences (a)–(c); Remark 2.
- [heuristic] The $\sum1/\sigma$ estimate of the fraction and the $\ln k$ guess.
- [open] Any bound on $\max h_6$ below $k-1$, or an $O(k/S)$ bound on the $h_6\ge1$ fraction, for this random construction at general $k$. No row beyond $k=4$ was run.

## Reproducing

`python3 -IB density4_hdist_seeds.py > density4_hdist_seeds.log`: 1 min 50 s wall on a shared host (load ≈ 13), peak RSS 23.5 MB. The layouts are seeded, so the run is deterministic; a second run of the final script was byte-identical to the committed log. The committed log has sha256 `f2634e6ac53e506f…`.

Follow-up: P6κ ([DENSITY4_HDIST_K8](DENSITY4_HDIST_K8.md)) adds $k=8$ rows ($L=6$, seeds 1–5).
