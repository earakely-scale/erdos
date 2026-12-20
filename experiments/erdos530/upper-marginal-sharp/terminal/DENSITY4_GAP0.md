# DENSITY4_GAP0: the Δ = 0 cross-pool event (Erdős #530, BOUND part P6j)

This note covers item 4 of "What is missing" in [DENSITY4_PROOF](DENSITY4_PROOF.md): a pair of pool $j$ that spans two wheels gets $w$ four-sets at once from a pool $j'\ne j$ (the "$\Delta=0$ case"). It covers **only this event**. It does not cover the wheel–wheel terms with $\Delta\ge1$ (those are in [DENSITY4_TAIL](DENSITY4_TAIL.md)), the wheel–region or region–region terms, or the within-pool load. It does not prove $P=O(T)$ and does not close P6.

Summary:

- **[proved on paper]** The exact count of $w$-subsets with every gap $>G$ is $\binom{P-(w-1)G}{w}$. A union bound gives $\Pr[\text{some pair at distance in }B]\le|B|\,w(w-1)/P$.
- **[proved on paper]** For fixed rulers, the event in pool $j$ is *exactly* "$\mathrm{pos}_j$ has two positions at a distance in $B_j$", where $B_j\subseteq[1,G_j]$ depends only on the rulers. Under the uniform-position model the event has probability $\le\frac{w(w-1)}{P}\sum_j|B_j|\le\frac{w(w-1)}{P}\bigl(\frac k2+\frac{S_{\max}}{30}H_k\bigr)$.
- **[exact computation]** At the logged rows, the exact model probability at the logged $P$ is between $0.054$ and $0.75$. Getting it down to $1/4$ needs $P/T$ between $103$ and $1296$. In general the probability is at least $1-e^{-w(w-1)/P}$ whenever some $B_j\ni1$, so it tends to 1 for $P=O(T)$ ([proved on paper], §2). **This is a negative result: with per-pool slots, and some $B_j\ni1$ as in every logged row, the event cannot be excluded at $P=O(T)$.**
- **[proved on paper]** One layout change makes the event impossible for every $P$: give every pool the common slot $\sigma=2S_{\max}+1$. The common-length rulers of DENSITY4_PROOF item 1 do **not** do this by themselves, and item 4's condition "$S_{j'}<\min_j\sigma_j$" is not sufficient (see §3).

Notation is DENSITY4_PROOF's: ruler $D_j$ with maximum $S_j$, slot $\sigma_j=2S_j+1$, $w$ wheel positions $\mathrm{pos}_j\subseteq\{0..P-1\}$, and $\mathrm{diff}(D)$ the 15 positive differences.

## 1. The minimum gap of a uniform $w$-subset

**Lemma 1 [proved on paper].** For $G\ge0$, the number of $w$-subsets $x_0<\dots<x_{w-1}$ of $\{0..P-1\}$ with every gap $x_{i+1}-x_i>G$ is $\binom{P-(w-1)G}{w}$ (read as 0 when $P-(w-1)G<w$). For a uniform $w$-subset $X$,
$$\Pr[\min\text{gap}\le G]=1-\frac{\binom{P-(w-1)G}{w}}{\binom Pw}=1-\prod_{i=0}^{w-1}\frac{P-(w-1)G-i}{P-i}.$$

*Proof.* $x_i\mapsto y_i=x_i-iG$ is a bijection onto the $w$-subsets $y_0<\dots<y_{w-1}$ of $\{0..P-1-(w-1)G\}$. The gaps decrease by exactly $G$, so "$>G$" becomes "$>0$", and $y_{w-1}=x_{w-1}-(w-1)G$. $\square$

The minimum pairwise distance of $X$ equals its minimum consecutive gap. So "min gap $\le G$" is the same as "some pair of $X$ at distance in $[1,G]$".

**Lemma 2 [proved on paper].** For any $B\subseteq\{1..P-1\}$,
$$\Pr[\exists\,p,p+g\in X,\ g\in B]\le\sum_{g\in B}\frac{(P-g)\,w(w-1)}{P(P-1)}\le|B|\,\frac{w(w-1)}{P}.$$
In particular, $\Pr[\min\text{gap}\le G]\le Gw(w-1)/P$.

*Proof.* Union bound over $g\in B$ and Markov's inequality for $N(g)=\#\{p\in X:p+g\in X\}$. Here $\mathbb E N(g)=(P-g)\frac{w(w-1)}{P(P-1)}$ (DENSITY4_PROOF Lemma 5), and $(P-g)/(P-1)\le1$ for $g\ge1$. $\square$

**[exact computation]** [density4_gap0.py](density4_gap0.py) part (a) enumerates every subset of $\{0..P-1\}$ for every $P\le20$. It checks Lemma 1 for all $w$ and all $G\le4$, and Lemma 2 for all $w$ and all 15 nonempty $B\subseteq\{1,2,3,4\}$: 4,200 checks, **0 failures**. The largest ratio of probability to bound is exactly 1, attained for example at $P=w=2$, $B=\{1\}$.

## 2. The event, exactly, and the union bound

A wheel pair of pool $j$ at positions $p<p'=p+g$ with labels $d,d'\in D_j$ has difference $\delta=\sigma_jg+(d'-d)$. It gets the $w$ four-sets from pool $j'$ iff $\delta\in\mathrm{diff}(D_{j'})$ (DENSITY4_PROOF Lemma 3, $\Delta=0$). A pair inside one wheel never does, since $\mathrm{diff}(D_j)\cap\mathrm{diff}(D_{j'})=\emptyset$. Define
$$B_{j,j'}=\{g\ge1:(\sigma_jg+(D_j-D_j))\cap\mathrm{diff}(D_{j'})\ne\emptyset\},\qquad B_j=\bigcup_{j'\ne j}B_{j,j'},\qquad G_{j,j'}=\Bigl\lfloor\frac{S_j+S_{j'}}{\sigma_j}\Bigr\rfloor.$$

**Lemma 3 [proved on paper].** (i) Pool $j'$ gives a $\Delta=0$ load to some wheel pair of pool $j$ iff $\mathrm{pos}_j$ contains two positions at a distance in $B_{j,j'}$. (ii) $B_{j,j'}\subseteq[1,G_{j,j'}]$. (iii) $G_{j,j'}=0$ iff $S_{j'}\le S_j$.

*Proof.* (i) Every wheel carries all six labels, so for positions $p,p+g\in\mathrm{pos}_j$ all 36 ordered pairs $(d,d')$ occur. (ii) $d'-d\ge-S_j$, so $\delta\ge\sigma_jg-S_j$, and $\delta\le S_{j'}$ forces $g\le(S_j+S_{j'})/\sigma_j$. (iii) $S_j+S_{j'}<2S_j+1$ iff $S_{j'}\le S_j$. $\square$

The event depends only on $\mathrm{pos}_j$ and the rulers, not on $\mathrm{pos}_{j'}$.

**Theorem 1 [proved on paper; the model is an assumption].** As in DENSITY4_PROOF Lemma 5, assume that given the rulers, each $\mathrm{pos}_j$ is a uniform $w$-subset of $\{0..P-1\}$. (The script draws everything from one seeded stream, so this is a modelling assumption, not a fact about a seeded run.) Then
$$\Pr[\text{some }\Delta=0\text{ event}]\le\frac{w(w-1)}{P}\sum_j|B_j|\le\frac{w(w-1)}{P}\sum_jG_j\le\frac{w(w-1)}{P}\Bigl(\frac k2+\frac{S_{\max}}{30}H_k\Bigr),$$
with $G_j=\max_{j'}G_{j,j'}$, $S_{\max}=\max_jS_j$ and $H_k=\sum_{i\le k}1/i$. With greedy rulers (DENSITY4_PROOF Lemma 1, $S_{\max}\le150k-34$), the right side is $\le\frac{w(w-1)}{P}k\bigl(\frac12+5H_k\bigr)$, which is $\le1/4$ once
$$P\ge4w(w-1)\,k\,\bigl(\tfrac12+5H_k\bigr).$$
If the positions of different pools are also independent, the probability is exactly $1-\prod_j\Pr[\text{no distance of }\mathrm{pos}_j\text{ in }B_j]$. When $B_j=\{1..b_j\}$ is an initial segment, Lemma 1 gives each factor exactly as $\binom{P-(w-1)b_j}{w}/\binom Pw$.

*Proof.* Union bound over $j$, then Lemma 3(i) and Lemma 2. For the last step: the $S_j$ are distinct, because $S_j\in\mathrm{diff}(D_j)$ and the difference sets are disjoint. Sorted, $S_{(i)}\ge15i$, because $i$ rulers have $15i$ distinct differences $\le S_{(i)}$. Then $G_{(i)}\le\frac{S_{(i)}+S_{\max}}{2S_{(i)}}\le\frac12+\frac{S_{\max}}{30i}$. $\square$

The bound involves $w^2$, not $T$. Since $w=T-h\approx T$, this route needs $P$ of order $T^2k\log k$. Even with the exact $\sum_j|B_j|$ (a small number at these $k$), it needs $P\approx4w^2\sum_j|B_j|$.

**Lower bound [proved on paper].** The upper bound is not just loose. If some $B_j$ contains $1$, the exact probability of the event is at least
$$\Pr[\min\text{gap of }\mathrm{pos}_j=1]=1-\prod_{i=0}^{w-1}\Bigl(1-\frac{w-1}{P-i}\Bigr)\ge1-\Bigl(1-\frac{w-1}P\Bigr)^w\ge1-e^{-w(w-1)/P}.$$
For $P=O(T)$ and $w=T-h$, this tends to 1 as $T\to\infty$. Every logged row with $k\ge2$ has $1\in B_j$ for some $j$ (§4). **So in this layout the $\Delta=0$ event cannot be excluded with $P=O(T)$, and a union bound over positions is not the issue: the event itself becomes likely.** It has to be removed by the layout (§3).

## 3. The fix, and what the common-length rulers do

**Common slot [proved on paper].** Give every pool the slot $\sigma=2S_{\max}+1$ instead of $2S_j+1$. Then for $g\ge1$, $\delta\ge\sigma-S_j\ge S_{\max}+1>S_{j'}$, so $B_{j,j'}=\emptyset$ for all $j,j'$ and every $P$. DENSITY4_PROOF Lemma 3 still holds: $\delta=\sigma\Delta+e$ with $|e|\le S_{j'}\le S_{\max}$ is still unique. The cost is that pool $j$'s wheel block is wider by a factor $(2S_{\max}+1)/(2S_j+1)$. How this changes $M$ and the within-pool loads is **[open]**; the script does not build this layout.

**Common-length rulers alone [proved on paper].** By Lemma 3(iii), the event is impossible for the pair $(j,j')$ only when $S_{j'}\le S_j$. Since the $S_j$ are distinct, this always fails for some pair once $k\ge2$: the shortest ruler's pool can be hit at $g=1$ by $\delta=S_j+1$. DENSITY4_PROOF item 4's condition "$S_{j'}<\min_j\sigma_j$" only gives $G_{j,j'}\le1$, not 0. For rulers with all $S_j\in[c_0k,ck]$ (item 1), $G_j\le\frac12+\frac c{2c_0}$. That gives $\sum_jG_j\le k\bigl(\frac12+\frac c{2c_0}\bigr)$: no $\ln k$, but still linear in $k$ and still multiplied by $w^2/P$.

## 4. The logged rows ([exact computation])

Part (b) of the script rebuilds each chosen layout of [density4_random.log](density4_random.log) with `density4_random.make_host` (imported, not edited) and asserts the logged labels. It then computes $G_{j,j'}$, $B_j$ and the bounds. In every logged row each $B_j$ is an initial segment $\{1..b_j\}$, so the "exact" column is the exact model probability.

| $L$ | $k$ | $w$ | $P$ | $\sum G_j$ | $\sum\lvert B_j\rvert$ | $\lvert B\rvert w(w-1)/P$ | exact Pr (model) | least $P$ with exact $\le1/4$ ($P/T$) | Thm 1 greedy-form least $P$ ($P/T$) |
|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 33 | 4,608 | 1 | 1 | 0.229 | 0.206 | 3,703 (103) | 15,629 (434) |
| 6 | 4 | 33 | 9,216 | 6 | 4 | 0.458 | 0.369 | 14,739 (409) | 66,235 (1840) |
| 6 | 8 | 33 | 9,216 | 14 | 12 | 1.375 | 0.750 | 44,127 (1226) | 135,526 (3765) |
| 8 | 2 | 61 | 65,536 | 1 | 1 | 0.056 | 0.054 | 12,783 (200) | 54,900 (858) |
| 8 | 4 | 61 | 32,768 | 5 | 5 | 0.559 | 0.429 | 63,708 (995) | 213,297 (3333) |
| 10 | 2 | 97 | 51,200 | 1 | 1 | 0.182 | 0.167 | 32,466 (325) | 145,268 (1453) |
| 10 | 4 | 97 | 204,800 | 6 | 4 | 0.182 | 0.166 | 129,597 (1296) | 537,510 (5375) |

At $k=1$ there is no other pool and every quantity is 0. The last column uses the actual $S_{\max}$ of the row in $\frac k2+\frac{S_{\max}}{30}H_k$. Per-pool $S_j$, $G_{j,j'}$ and $B_j$ are in the log.

- **In the logged (seed 1) layouts the event never occurs** (0 position pairs at a distance in $B_j$, all rows). This agrees with the log another way: an event would put load $\ge w$ on a two-position wheel pair, but the logged maximum two-position loads are 17–25, below $w$. (DENSITY4_PROOF cites the *cross-pool* class $\le4$ for this. That class counts pairs **between** pools, so it says nothing about this event. The conclusion stands because of the two-position class.)
- **The same $(h,P)$ with layout seeds 2–5** (unsearched layouts, loads not tested) have 0–2 gap events each: 10 in total, and 8 of the 28 layouts at $k\ge2$ have at least one.
- **[heuristic]** Under the model, the probability that all seven $k\ge2$ seed-1 rows avoid the event is $\prod(1-p)\approx0.047$. The zeros are therefore probably a selection effect of the search. An event gives load $w=T-3$ plus the pair's other four-sets, which exceeds $T-1$ whenever those number at least 3, so the search rejects that candidate and moves on. This is not checked here.

## [open]

- Whether the common-slot layout keeps the other loads and $t/(MV)^{1/3}$ of DENSITY4_RANDOM. Not built.
- Everything outside the $\Delta=0$ event: ww with $\Delta\ge1$ (DENSITY4_TAIL), wr, rr, and the within-pool loads.

## Reproducing

`python3 -IB density4_gap0.py > density4_gap0.log` (assertions on; stdlib, plus imports of the sibling density4_random.py, unchanged). Wall time 4 min 20 s on one core, peak RSS 19.9 MB. Most of the time is the subset enumeration at $P\le20$ and rebuilding the layouts for seeds 2–5. Two runs gave byte-identical logs (sha256 `66aa1e17…`). No existing script or log changes.

The common-slot layout of §3 is built and measured in [DENSITY4_SLOT](DENSITY4_SLOT.md).
