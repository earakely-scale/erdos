# DENSITY4_WHEEL: which pair class rejects small P in DENSITY4_RANDOM, and how P* scales (Erdős #530, BOUND part P6e)

Follow-up to [DENSITY4_RANDOM](DENSITY4_RANDOM.md) (P6a). That note's log prints only "N pairs with wrong initial load" for each rejected candidate. This note sorts those pairs by class, names the binding class, and proves an exact formula for its load. It does **not** claim $P=O(T)$, $t=\Theta((MV)^{1/3})$, or that P6 is closed. In fact, for this layout's random wheel positions, $P^*$ grows like $w^{5/2}$, not like $T$ (the upper bound is proved, the matching lower side is [heuristic]).

- **[exact computation]** At $L=6,8,10$ and $k=1,2$ (layout seed 1, $h=3$, P6a's grid), **wheel same position** is the binding class. At $k=1$ it accounts for every bad pair of every rejected candidate. At $k=2$ it is the only class present in every rejected candidate, and it has the most bad pairs in every rejected candidate but one ($L=6$, $k=2$, $P/T=32$: bad $=59$ = wheel two positions 24 + region 20 + wheel same 15). For seed 1 the other classes (region, wheel two positions, marks $\ne T$) fail only at $k=2$ and only through cross-pool coincidences. This does not hold for every seed: at $k=1$, **wheel two positions** can also reach $T$ ($L=6$ seeds 2 and 5, below).
- **[proved on paper; asserted on every candidate]** At $k=1$, a pair $\{(p,x),(p,y)\}$ of one wheel row has initial load exactly
  $$\mathrm{load}=(w-1)+2a(p)+[\,D_y-D_x\text{ is a record length}\,],\qquad a(p)=\#\{d>0:\ p\pm d\in\mathrm{pos}\},$$
  so $a(p)$ is the number of 3-term APs of wheel positions centred at $p$. Since $T=w+h$, with $h=3$ **a row is bad iff $a(p)\ge2$, and then all 15 of its pairs are bad**. With $a(p)=1$ and a record-length difference, the load is $T-1$, the structural near-miss. At $k\ge2$ the load is this plus the number of pairs in the other blocks at difference $D_y-D_x$ (asserted).
- **[proved on paper]** $\mathbb E[\#\text{bad rows}]\le N(P)\,(w)_5/(P)_5\approx w^5/(24P^2)$, with $N(P)=\sum_{p<P}\binom{\min(p,P-1-p)}{2}$. So $P\ge(1+o(1))\,w^{5/2}/\sqrt{12}$ makes this class clean with probability $\ge1/2$.
- **[exact computation]** At $k=1$, over seeds 1–5 on the $\sqrt2$ grid, $P^*$ is: $L=6$ ($w=33$): 1629, 814, 1629, 1629, 2304. $L=8$ ($w=61$): 5792, 5792, 5792, 11585, 5792. $L=10$ ($w=97$): 12800, 12800, 36203, 12800, 12800. In every seed and row but one, the least $P$ at which *all* classes are clean ($P_{\rm all}$) equals $P^*$. The exception is $L=6$ seed 2: at $P=814$ wheel same position is clean, but there are 12 bad pairs, all load $\ge T$ in class **wheel two positions** (max load 38 vs $T=36$), so $P_{\rm all}=1629$. Wheel two positions also has bad pairs at $L=6$ seed 5 ($P=576$: 18 of 63; $P=1152$: 6 of 21; max load 37; from `analyse(6,'ordinary',1,3,P,5)`, the log prints only the totals 63/45 and 21/15), but there wheel same position is bad as well, so $P_{\rm all}=P^*$. $P_{\rm all}$ (`P_all` in Part 2 of the log) counts every class.
- **[heuristic]** Hence $P^*/T\approx w^{3/2}/\sqrt{24\ln2}$ for this layout: $P^*/T$ grows like $T^{3/2}$, not $O(1)$. That growth is only from the random choice of `pos`. A **Sidon** position set has $a(p)\le1$ everywhere [proved on paper, below], and Sidon $w$-sets fit in $P=O(w^2)$.

## Part 1: bad pairs by class ([exact computation])

[density4_wheel_load.py](density4_wheel_load.py) imports density4_random's `make_host`, `BlockRefiner` and `initial_loads` unchanged. For each candidate it recounts every pair's load from the four-set index and sorts it:

- **Kind:** `load>=T` (a non-mark pair), `mark!=T`, or `uncovered` (a mark in no four-set).
- **Class:** `initial_loads`'s classes (region, wheel same position, wheel two positions, wheel–region, cross-pool), plus `mark` for the marks.

It asserts that its bad-pair total equals `len(bad)` from `density4_random.initial_loads` on every candidate. The totals and the accepted $P$ match density4_random.log line for line: 45/15/15 → 4608 at $L=6,k=1$; 170/59/6 → 4608; 255/60/60 → 8192; 666/318/30/30/10/72 → 65536; 720/300/45 → 12800; 1664/663/165/45/30 → 51200. In each row the candidate after the last rejection passes, so the first `bad=0` is exactly P6a's chosen $P$.

| $L,k$ | rejected $P/T$: bad pairs, wheel-same share | accepted $P/T$ |
|---|---|---|
| 6,1 | 16: 45 (45), 32: 15 (15), 64: 15 (15) | 128 |
| 6,2 | 16: 170 (124), 32: 59 (15; region 20, two-pos 24), 64: 6 (4; marks 2) | 128 |
| 8,1 | 16: 255 (255), 32: 60 (60), 64: 60 (60) | 128 |
| 8,2 | 16: 666 (633), 32: 318 (306), 64: 30 (30), 128: 30 (30), 256: 10 (8), 512: 72 (64) | 1024 |
| 10,1 | 16: 720 (720), 32: 300 (300), 64: 45 (45) | 128 |
| 10,2 | 16: 1664 (1619), 32: 663 (660), 64: 165 (156), 128: 45 (45), 256: 30 (30) | 512 |

At $k=1$ the bad count is always $15\times$ the number of rows with $a(p)\ge2$ (asserted, logged as `centres_with_2a>=4`). At $k=2$ some late rejections have no such centre ($L=6$, $P/T=64$; $L=8$, $P/T=256,512$). There the excess comes from the cross-pool term. The log's `extra` histogram shows it: the extra load comes in whole label pairs, the same $+1$ to $+6$ on all $w$ rows of a pool (counts are multiples of $w$), as the identity predicts, since it depends only on $\delta=D_y-D_x$. Which pairs of the other block sit at that difference is not broken down here. The max loads per class are in the log. Region stays $\le 61$, wheel–region $\le 13$ and cross-pool $\le 13$, all below $T$ except region at $L=6,k=2,P/T=32$ (43 against $T=36$).

## Part 2: the identity and $P^*$

**Proposition [proved on paper].** Let $k=1$, $p\in\mathrm{pos}$, $x<y$ label indices, $\delta=D_y-D_x$. Then the number of additive four-sets containing $\{\omega+\mathrm{slot}\,p+D_x,\ \omega+\mathrm{slot}\,p+D_y\}$ is $(w-1)+2a(p)+[\delta\in\{\text{record lengths}\}]$.

*Proof.* A four-set $a<b<c<d$, $a+d=b+c$, contains the pair $\{\alpha,\beta\}$ exactly when the complementary pair $\{\gamma,\varepsilon\}$ is disjoint from it and has the same difference ($\{a,b\},\{c,d\}$ or $\{a,c\},\{b,d\}$) or the same sum ($\{a,d\},\{b,c\}$). A pair cannot have both, so the load counts disjoint pairs with difference $\delta$ plus disjoint pairs with sum $\sigma=2\omega+2\,\mathrm{slot}\,p+D_x+D_y$. Write $s=\mathrm{slot}=2S+1$.

*Difference $\delta\le S$.*
- Wheel pairs in one row $q$ with difference $\delta$ are exactly $(q,x),(q,y)$, because the 15 label differences are distinct. That gives $w-1$ pairs for $q\ne p$.
- Wheel pairs in two rows have $|s(q'-q)+D_b-D_a|\ge s-S>S$.
- Wheel–region pairs differ by at least $\omega-\rho>S$.
- Region pairs inside one record block $e$ are the sites $u-(S+1)B_j$, $u$, $u+d_e$, $u+d_e+(S+1)B_j$ with $B_j\ge1$ for $j\ge1$. Their differences are $d_e$ (the mark) or at least $S+1$. Sites of different blocks differ by at least $R_r-b_w>S$.
- So exactly one region pair (the mark) has difference $\delta$ when $\delta$ is a record length, and none otherwise.

*Sum $\sigma$.*
- Region–region sums are at most $2\rho<2\omega$. Region–wheel sums are at most $\rho+\omega+W<2\omega$, since $\omega\ge W+\rho+1$.
- A wheel pair $(q,a),(q',b)$ has sum $\sigma$ iff $s(q+q'-2p)=D_x+D_y-D_a-D_b$. The right side has absolute value $\le2S<s$, so $q+q'=2p$ and $D_a+D_b=D_x+D_y$. Sidon with doubles then forces $\{a,b\}=\{x,y\}$.
- If $q=q'=p$ this is the pair itself. Otherwise $\{q,q'\}=\{p-d,p+d\}\subseteq\mathrm{pos}$, and each such $d$ gives two disjoint pairs ($x$ on the left or on the right): $2a(p)$ in total. ∎

At $k\ge2$, DENSITY3 Lemma 1 says the only extra four-sets are 2+2 across two blocks with equal differences. The script asserts that the load exceeds the formula by exactly $\sum_{j'\ne j}\#\{\text{pairs of block }j'\text{ at difference }\delta\}$, on every pair of every candidate.

**Consequence.** $T=w+h$, so the pair is bad iff $2a(p)+[\cdot]\ge h+1$. At $h=3$ that means $a(p)\ge2$, independent of $x,y$. Every bad row contributes exactly 15 bad pairs.

**First-moment bound [proved on paper].** If $a(p)\ge2$ then $p,p\pm d_1,p\pm d_2\in\mathrm{pos}$ for some $0<d_1<d_2\le\min(p,P-1-p)$. That is 5 distinct points of a uniform $w$-subset of $[0,P)$, so
$$\Pr[\exists\text{ bad row}]\le\mathbb E[\#\text{bad rows}]\le N(P)\frac{(w)_5}{(P)_5},\quad N(P)=\sum_{p=0}^{P-1}\binom{\min(p,P-1-p)}{2}=\frac{P^3}{24}(1+O(1/P)).$$
So $\Pr[\text{class clean}]\ge1/2$ once $N(P)(w)_5/(P)_5\le1/2$, i.e. for $P\ge(1+o(1))\,w^{5/2}/\sqrt{12}$. The script computes the bound exactly on the grid. The least grid $P$ with $E\le1/2$ is 1629 ($w=33$), 8192 ($w=61$) and 25600 ($w=97$).

**Comparison with the measured $P^*$ ([exact computation]; seeds 1–5, $k=1$).**

| $L$ | $w$ | $P^*$ per seed | median $P^*/T$ | grid $P$ with first-moment $E\le1/2$ | $w^{5/2}/\sqrt{12}$ |
|---|---|---|---|---|---|
| 6 | 33 | 1629, 814, 1629, 1629, 2304 | 45.2 | 1629 | 1806 |
| 8 | 61 | 5792, 5792, 5792, 11585, 5792 | 90.5 | 8192 | 8389 |
| 10 | 97 | 12800, 12800, 36203, 12800, 12800 | 128 | 25600 | 26751 |

The union bound is close to tight: the Monte Carlo in part 3 of the log (2000 uniform $w$-sets, `Random(7)`) gives mean bad rows $0.39, 0.77, 1.68$ against bounds $0.45, 0.89, 1.97$ at $(w,P)=(33,1629),(61,5792),(97,12800)$. The measured median $P^*$ sits a little below the bound's $P$ because $P^*$ is the first clean draw, not the point where half the draws are clean: $\Pr[\text{clean}]$ is $0.68, 0.47, 0.20$ at those points. At $L=10$, four of five seeds were clean at $P=12800$ although $\Pr\approx0.2$ there; that is a lucky draw (the seed-3 value 36203 is typical).

**Fit [heuristic].** Bad rows are close to Poisson with mean $\approx w^5/(24P^2)$, so the median threshold is $P\approx w^{5/2}/\sqrt{24\ln2}\approx0.245\,w^{5/2}$. The measured medians give $P^*/w^{5/2}=0.260, 0.199, 0.138$. They are consistent within the grid's factor $\sqrt2$ and the seed spread, but five seeds do not pin the constant. In terms of $T$: $P^*/T\asymp T^{3/2}$ for this layout.

**Sidon positions [proved on paper].** If pos is a Sidon set, then $a(p)\le1$ for every $p$: two different $d_1,d_2$ would give $(p-d_1)+(p+d_1)=(p-d_2)+(p+d_2)$. Then every wheel-same-position load is $\le w+2=T-1$ at $h=3$, and this class never rejects. Sidon $w$-sets exist in $[0,P)$ with $P=(1+o(1))w^2$ (Erdős–Turán / Singer). This says nothing about the cross-pool term at $k\ge2$ or the other classes, and Sidon positions are not tested here.

## What is not done

- No claim about $M$ or the ratio $t/(MV)^{1/3}$ asymptotics. At these sizes $M$ is dominated by the record region ($\rho$), not by the wheel block $sP$, so the $w^{5/2}$ growth of $P^*$ does not yet show in $M$. Where $sP$ dominates, random positions cost a factor $T^{3/2}$ in $M$ over $P=O(T)$ [heuristic].
- The cross-pool part at $k\ge2$ is only measured (identity asserted), not bounded.
- No run with Sidon positions.

## Reproducing

`python3 density4_wheel_load.py > density4_wheel_load.log` (assertions on). **Runtime: 8 min 19 s wall on one core, peak RSS 352 MB.** Parts 1–2 alone took 3 min 53 s (`python3 density4_wheel_load.py part1`, `part2`, `part3` run one part). Two independent runs gave byte-identical logs (sha256 `06d4bc3a98b81d02…`); scripts/check.sh passes (rc 0). The script does not touch density4_random.py or its log.

Sidon wheel positions are run in [DENSITY4_SIDON](DENSITY4_SIDON.md) (P6m).
