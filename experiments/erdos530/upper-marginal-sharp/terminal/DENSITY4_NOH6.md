# DENSITY4_NOH6: a slot rule with no $m=6$ cross-pool coincidences, and its cost in $M$ (Erdős #530, BOUND part P6s)

[DENSITY4_HDIST](DENSITY4_HDIST.md) found that nearly all of Theorem 3's sum form ([DENSITY4_TAIL](DENSITY4_TAIL.md)) comes from the 1.3–3.7% of wheel pairs with $h_6\ge1$. Those are the pairs whose difference $\delta$ is a multiple $\sigma_{j'}\Delta$, $\Delta\ge1$, of another pool's slot. DENSITY4_TAIL leaves open whether a layout can avoid them. This note gives a slot-and-position rule that avoids them for every wheel pair. In fact it makes the whole cross-pool wheel–wheel load zero. The note proves this on paper, checks it exactly on all seven $k\ge2$ rows of [DENSITY4_RANDOM](DENSITY4_RANDOM.md), and measures what it costs in $M$ and in $t/(MV)^{1/3}$. It does **not** close P6: the other load classes are untouched here, although the script's acceptance test checks all of them on these layouts.

Notation is DENSITY4_TAIL's and DENSITY4_HDIST's. Pool $j$ has ruler $D_j=\{0<\dots<S_j\}$ (Sidon with doubles, and the 15 positive differences of different pools pairwise disjoint), slot $\sigma_j$, and $w$ positions $\mathrm{pos}_j\subseteq\{0,\dots,P-1\}$. Its wheel sites are $\omega_j+\sigma_jp+d$ ($p\in\mathrm{pos}_j$, $d\in D_j$) inside its block. Let $E_j=\{0\}\cup\pm\mathrm{diff}(D_j)$, so that $|e|\le S_j$ for $e\in E_j$.

## The rule

- $c=2S_{\max}+1$, with $S_{\max}=\max_jS_j$.
- $\sigma_j=c\,u_j$, where $u_0<\dots<u_{k-1}$ are the first $k$ primes $\ge b$, and $b\ge w$.
- **Position rule:** for every $j'\ne j$, the positions of pool $j$ are pairwise distinct mod $u_{j'}$.

Since $u_j\ge2$, $\sigma_j\ge2c>2S_j+1$, so DENSITY4_PROOF Lemma 3's decomposition $\delta=\sigma_{j'}\Delta+e$ with $|e|\le S_{j'}$ is still unique **if it exists**. It need not exist, and then every multiplicity of $\delta$ against pool $j'$ is $0$ (see Theorem 1(c)).

## Theorem 1 [proved on paper]

Under the rule, take any wheel pair of any pool $j$, with difference $\delta>0$. Then for every $j'\ne j$:

(a) $\sigma_{j'}\nmid\delta$, so $m_{j'}\ne6$ and $h_6(\pi)=0$;

(b) $\delta$ is not a wheel-pair difference of pool $j'$, so $\mathrm{ww}_{j'}(\delta)=0$;

(c) a short-remainder decomposition $\delta=\sigma_{j'}\Delta_{j'}+e_{j'}$ with $|e_{j'}|\le S_{j'}$ is unique if it exists, but it need not exist (for example at the searched $(6,2,2304)$, pool-0 sites $16549523$ and $16558891$ differ by $9368$, which is $1046$ from the nearest multiple of pool 1's slot $5207$, beyond $S_1=63$). When it does not exist, every multiplicity $m_{j'}$ is $0$ by definition. When it exists, we never have $|e_{j'}|\in\mathrm{diff}(D_{j'})$. So $h_1(\pi)=0$, and there is no $\Delta=0$ event.

Hence $H(\pi)=0$ for every wheel pair, and the term $L'(\pi)$ that Theorem 3 bounds is identically $0$. No tail bound is needed for it.

*Proof.* Write $\delta=\sigma_jg+e$ with $g=p'-p\ge0$ and $e=d'-d\in E_j$. If $g=0$ then $e\in\mathrm{diff}(D_j)$, so $e>0$. Since $\delta>0$ and $|e|\le S_j<\sigma_j$, we also have $g\ge0$, and $g\le P-1$.

(a) Suppose $\sigma_{j'}\mid\delta$. Since $c\mid\sigma_{j'}$ and $c\mid\sigma_jg$, we get $c\mid e$. But $|e|\le S_j<c$, so $e=0$. Then $g\ge1$ and $c\,u_{j'}\mid c\,u_jg$, so $u_{j'}\mid u_jg$. Since $u_{j'}\ne u_j$ are primes, $u_{j'}\mid g$. But $g=p'-p$ is a difference of two distinct positions of pool $j$, and these are distinct mod $u_{j'}$. That is a contradiction.

(b) Suppose $\delta=\sigma_{j'}g'+e'$ with $g'\ge0$ and $e'\in E_{j'}$. Reducing mod $c$ gives $e\equiv e'$. Since $|e-e'|\le S_j+S_{j'}<c$, in fact $e=e'$. But $E_j\cap E_{j'}=\{0\}$ because the differences are disjoint, so $e=e'=0$. Then $u_jg=u_{j'}g'$ with $g\ge1$, so $u_{j'}\mid g$, the same contradiction as in (a).

(c) If no short-remainder decomposition exists there is nothing to prove. Otherwise $e_{j'}\equiv\delta\equiv e\pmod c$ and $|e_{j'}-e|<c$, so $e_{j'}=e$. If $|e_{j'}|\in\mathrm{diff}(D_{j'})$ then $e\ne0$ and $|e|\in\mathrm{diff}(D_j)\cap\mathrm{diff}(D_{j'})=\varnothing$, a contradiction. A $\Delta=0$ event needs $\delta=e_{j'}$ with $|e_{j'}|\in\mathrm{diff}(D_{j'})$, which is the same case. $\square$

**The rule can always be satisfied [proved on paper].** For $u_{j'}\ge w$ and $P\ge w$, the positions $\{0,\dots,w-1\}$ satisfy it. The script draws random positions instead (see below).

**What any rule must pay [proved on paper].** Take any layout with $h_6=0$ on all two-position pairs whose two endpoints have the same label ($e=0$, $\delta=\sigma_jg$). For every $j'\ne j$ it needs $\sigma_{j'}\nmid\sigma_jg$ for all $g\in(\mathrm{pos}_j-\mathrm{pos}_j)\setminus\{0\}$. That means the positions of $j$ are distinct mod $v_{jj'}=\sigma_{j'}/\gcd(\sigma_j,\sigma_{j'})$, so $v_{jj'}\ge w$, and hence $\sigma_{j'}\ge w$ and $\mathrm{lcm}(\sigma_j,\sigma_{j'})\ge w^2$. This forces only slots of size $\ge w$, while the rule above uses slots of about $(2S_{\max}+1)\,w$. **[open]** Whether some rule with slots $O(w+S)$ also kills the $e\ne0$ coincidences, for example with $\gcd(\sigma_j,\sigma_{j'})=1$ and positions avoiding $|E_j|=31$ residues of $g$ mod $\sigma_{j'}$. Here the common factor $c$ is what rules out $e\ne0$.

## Method ([exact computation])

[density4_noh6.py](density4_noh6.py) imports `density4_random` and `density4_hdist` unchanged. It changes only these lines:

- **`make_host`** is copied from density4_random. It draws the $k$ pools with `density4_random.make_pool`, called unchanged with the same rng stream, so labels, record regions, marks and helpers are density4_random's at the same $(L,k,h,P)$. It then replaces each pool's wheel block: slot $c\,u_j$, new positions, and $\omega_j$ and the rows recomputed with make_pool's own formulas. The script asserts that the old $\omega$ matches that formula. The pool-assembly lines are copied unchanged.
- **Positions** come from a separate seeded rng (`density4_noh6:…`). Each pool takes them greedily at random from $\{0..P-1\}$, keeping them distinct mod every other pool's prime. If a pool gets stuck, $b$ grows by $\lceil w/4\rceil$ and every pool is redrawn. Only $L=6$, $k=8$ needed this, ending at $b=42$; every other row has $b=w$.
- **The search and replay are density4_random's**, run unchanged with this `make_host` patched into the module. It is the same search: $h=3$ first, $P=T\cdot2^i$ ascending from $16T$; it requires every mark load exactly $T$, every other initial pair load $<T$, and a lex replay that is marks-only and certified. It then checks the same 7 orders and assertions, and the same comparison with DENSITY2_TIES.

At the accepted layout of each row, the script then:

- rebuilds the pool dicts that `density4_hdist.pair_stats` reads, with the **new** slots, and asserts each pool's positions and ruler against the rows;
- asserts the position rule;
- enumerates **every** wheel pair of every pool, $k\binom{6w}2$ of them (asserted), and asserts $h_6=0$, $h_1=0$ and no $\Delta=0$ event, which is Theorem 1(a),(c);
- computes the realised cross-pool load $L'(\pi)=\sum_{j'\ne j}\mathrm{ww}_{j'}(\delta)$ over every pair of wheel sites with `density4_hdist.realised_max_load`, and asserts that it is $0$, which is Theorem 1(b);
- prints $P$, $M$, $t$, the ratio and the max initial loads per class beside the values it parses from density4_random.log.

**Fixed $P$ (revision 2).** For each row the script also builds the rule's layout at density4_random's **own** accepted $P$ (same $h=3$, seed 1; `at_fixed_P`). It runs the same per-pair checks (position rule; every wheel pair has $h_6=h_1=0$ and no $\Delta=0$ event; realised cross-pool ww load $0$). It then tests that layout exactly as density4_random.search tests one candidate: `initial_loads` first, then, if those pass, the lex replay with `end_stats` and `lex_ok`. It prints the verdict (with the number of bad pairs and how many of them are same-position wheel pairs), the max initial loads, $M$, $t$ and the ratio beside density4_random.log's. Positions at a different $P$ come from a different seeded stream, so this layout is not the searched one with a larger $P$.

## Results ([exact computation], [density4_noh6.log](density4_noh6.log))

Every row passes every assertion: $h_6=h_1=0$, no $\Delta=0$ event, and a realised cross-pool ww load of $0$ on all wheel pairs (39,006 to 676,284 per row).

| $L$ | $k$ | $w$ | $c$ | $u_j$ | $P$ (random) | $M$ | $M/M_{\rm random}$ | $t/(MV)^{1/3}$ (random) | ratio factor |
|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 33 | 127 | 37, 41 | 2,304 (4,608) | 270,545,809 | 14.6 | 0.0170 (0.0415) | 0.410 |
| 6 | 4 | 33 | 291 | 37–47 | 2,304 (9,216) | 4,395,095,174 | 6.7 | 0.0134 (0.0253) | 0.531 |
| 6 | 8 | 33 | 683 | 43–73 | 4,608 (9,216) | 147,210,056,868 | 30.0 | 0.0083 (0.0259) | 0.322 |
| 8 | 2 | 61 | 105 | 61, 67 | 16,384 (65,536) | 2,532,954,529 | 15.1 | 0.0112 (0.0277) | 0.404 |
| 8 | 4 | 61 | 333 | 61–73 | 16,384 (32,768) | 53,495,301,518 | 29.6 | 0.0081 (0.0250) | 0.324 |
| 10 | 2 | 97 | 121 | 97, 101 | 25,600 (51,200) | 6,851,530,868 | 51.9 | 0.0102 (0.0381) | 0.268 |
| 10 | 4 | 97 | 313 | 97–107 | 51,200 (204,800) | 235,104,538,937 | 22.9 | 0.0063 (0.0179) | 0.351 |

$t$ is unchanged ($t=kw$). Max initial loads per class (new, then random):

| $L$ | $k$ | cross-pool | region | wheel same pos. | wheel two pos. | wheel–region |
|---|---|---|---|---|---|---|
| 6 | 2 | 1 / 3 | 19 / 20 | 35 / 35 | 30 / 23 | 2 / 6 |
| 6 | 4 | 1 / 4 | 19 / 23 | 35 / 35 | 30 / 21 | 2 / 12 |
| 6 | 8 | 2 / 3 | 23 / 25 | 35 / 35 | 25 / 25 | 6 / 7 |
| 8 | 2 | 1 / 2 | 23 / 19 | 63 / 63 | 18 / 17 | 2 / 6 |
| 8 | 4 | 1 / 3 | 19 / 21 | 63 / 63 | 23 / 21 | 2 / 7 |
| 10 | 2 | 1 / 3 | 19 / 23 | 99 / 99 | 24 / 21 | 2 / 7 |
| 10 | 4 | 2 / 3 | 21 / 24 | 99 / 99 | 24 / 22 | 1 / 6 |

(The `cross-pool` column is DENSITY4_RANDOM's count of pairs whose two endpoints lie in different pools. That is a different quantity from the cross-pool ww load $L'$; see DENSITY4_HDIST.)

- **[exact computation]** The accepted $P$ is $2$–$4\times$ **smaller** than density4_random's at every row. The full layout still passes the search's acceptance test and all 7 replay orders.
- **[exact computation]** $M$ grows by a factor of $6.7$–$51.9$, so the ratio $t/(MV)^{1/3}$ falls by a factor of $0.27$–$0.53$. The new layouts are worse on the ratio at every row.

### At density4_random's own $P$ (fixed-$P$ comparison, revision 2)

**[exact computation]** The rule's layout built at the $P$ that density4_random accepted (same $h=3$, seed 1), tested as one search candidate. On all 7 rows every wheel pair has $h_6=h_1=0$ and no $\Delta=0$ event, and the realised cross-pool ww load is $0$ (asserted).

| $L$ | $k$ | $P$ | $u_j$ | verdict | max initial loads (new / random): cross, region, same pos., two pos., wheel–region | $M$ | $M/M_{\rm random}$ | ratio (random) |
|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 4,608 | 37, 41 | accepted (lex certified, end load 122<216) | 1/3, 19/20, 35/35, 17/23, 2/6 | 423,717,575 | 22.8 | 0.0146 (0.0415) |
| 6 | 4 | 9,216 | 37–47 | accepted (end load 108<216) | 1/4, 23/23, 35/35, 17/21, 2/12 | 23,668,502,648 | 36.0 | 0.0077 (0.0253) |
| 6 | 8 | 9,216 | 43–73 | **rejected**: 15 same-position wheel pairs with load 37 ≥ T=36 | 2/3, 23/25, **37**/35, 22/25, 2/7 | 252,769,048,343 | 51.6 | 0.0070 (0.0259) |
| 8 | 2 | 65,536 | 61, 67 | accepted | 1/2, 19/19, 63/63, 12/17, 1/6 | 10,547,550,096 | 63.0 | 0.0070 (0.0277) |
| 8 | 4 | 32,768 | 61–73 | accepted | 1/3, 21/21, 63/63, 23/21, 1/7 | 119,331,682,334 | 66.1 | 0.0062 (0.0250) |
| 10 | 2 | 51,200 | 97, 101 | **rejected**: 15 same-position wheel pairs with load 101 ≥ T=100 | 3/3, 23/23, **101**/99, 23/21, 2/7 | 13,289,926,018 | 100.7 | 0.0082 (0.0381) |
| 10 | 4 | 204,800 | 97–107 | accepted | 2/3, 23/24, 99/99, 17/22, 2/6 | 1,056,079,298,210 | 102.9 | 0.0038 (0.0179) |

$t$ is unchanged at every row. "End load" is the lex replay's max end vertex load against $V$; the accepted rows' full lines are in the log.

- **[exact computation]** At the baseline $P$, 5 of 7 rows are accepted and 2 are rejected. Each rejection is 15 same-position wheel pairs at load $\ge T$: ten at $T+1$ and five at exactly $T$. These pairs lie within one wheel row of one pool. Why they reach $T$ and $T+1$ at this $P$ (whose position draw differs from the searched one) and not at the searched $P$ is answered in [DENSITY4_NOH6_MONO](DENSITY4_NOH6_MONO.md): the row's position is the centre of two 3-term APs of the pool's positions, and a midpoint rule fixes both rows. So acceptance is not monotone in $P$ for this rule on these rows; the searched $P$ in the first table is the least accepted $P$ on the grid $16T\cdot2^i$.
- **[exact computation]** At fixed $P$ only the slots change $M$: $M$ grows $22.8$–$102.9\times$ and the ratio falls by a factor $0.21$–$0.35$, more than at the searched $P$ ($6.7$–$51.9\times$, $0.27$–$0.53$). The factor grows with $L$ ($T$): about $23$–$52$ at $L=6$, $63$–$66$ at $L=8$, $101$–$103$ at $L=10$, roughly $T$, as the heuristic below predicts.

## What the rule costs (item 5)

- **[heuristic]** With the wheel block dominating the width (as at $k\ge2$, DENSITY4_RANDOM), $M$ is about $\sigma_{\max}P$ times the block-index factor, which is unchanged. The rule multiplies the slot by about $u_j\cdot c/(2S_j+1)$, with $u_j\ge w=T-h$ and $c/(2S_j+1)\ge1$. Any gain must come from $P$.
- **[exact computation]** On the rows, the largest slot grows by $35$–$105\times$ against density4_random.log's largest $2S_j+1$. Per pool the factor is $35$–$600\times$, since $c$ uses $S_{\max}$. With the $2$–$4\times$ smaller $P$, that gives the measured $M$ factors of $6.7$–$52$. The comparison uses the labels logged at density4_random's own $P$.
- **[heuristic]** For fixed $k$ as $T\to\infty$, $u_j\sim w\sim T$, and the measured $P$ gain is only a constant. At fixed $P$ (table above) the measured $M$ factor is $\approx T$ at $L=8,10$. So the rule costs a **power, not a constant or a log**: $M$ grows by $\Theta(T)$, and the ratio by $\Theta(T^{-1/3})$, unless $P$ can be cut by a factor of order $w$. Nothing here suggests that it can, since $P\ge w$ always holds.
- **[open]** Whether this price is necessary. The lower bound above forces only $\sigma\ge w$, not $\sigma\approx S\,w$. A cheaper rule would need to handle the $e\ne0$ coincidences without a common factor $c>2S_{\max}$.

The trade-off, then, is that this rule removes the term that dominated Theorem 3's sum form (DENSITY4_HDIST) at a polynomial cost in $M$. On the ratio, the random layouts stay better at every row here.

## Reproducing

`python3 -IB density4_noh6.py > density4_noh6.log`. Per-row times (search, checks and the fixed-$P$ build together) go to stderr: 11, 53, 175, 24, 61, 33, 94 s. The run took **7 min 30 s** wall on a shared 4-core host (load about 19), with **peak RSS 0.80 GB** (`/usr/bin/time -v`). `python3 -IB density4_noh6.py L k` runs one row. The log has sha256 `cd95524f5693dc5c…`. Revision 2 only adds lines (the `FIXED` blocks and the `FIXED-P SUMMARY`); every line of the first submission's log is unchanged.

## Claims

- [proved on paper] Theorem 1 (a)–(c); the rule is satisfiable; the necessary condition $\sigma_{j'}/\gcd(\sigma_j,\sigma_{j'})\ge w$ for any layout with $h_6=0$ on the $e=0$ pairs; the slot-factor part of the cost.
- [exact computation] On all 7 rows, at the searched $P$ and at density4_random's $P$: every wheel pair has $h_6=h_1=0$ and no $\Delta=0$ event, and the realised cross-pool ww load is $0$. The searched layouts pass density4_random's search and replay; at density4_random's $P$, 5 rows are accepted and $(6,8)$, $(10,2)$ are rejected (15 same-position pairs each). The $P$, $M$, ratio and load tables.
- [heuristic] The cost is $\Theta(T)$ in $M$ (a power of $T$ in the ratio) asymptotically.
- [open] A cheaper rule with slots $O(w+S)$; $P=O(T)$; the $\Delta=0$, wr, rr and within-pool loads in general (this note only checks them on these layouts).
- [DENSITY4_CHEAP](DENSITY4_CHEAP.md) gives exact fixed-ruler slot minima at $(L,k)=(6,2),(6,4)$ and a cheaper general rule for $h_6=0$.
