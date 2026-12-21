# Two-position wheel pairs under the midpoint rule

A two-position wheel pair can exceed the initial-load threshold even when every pool has **zero** three-term progressions of positions. In a rule-admissible layout at $(L,k,P)=(6,2,4608)$, one such pair has 95 wheel-only completions and $T=36$. The controlling statistic in this example is the number of position pairs with the same gap.

## Wheel-only count [proved on paper]

Fix a pool $j$ with a set $Q$ of $w=T-h$ positions, a slot $\sigma>2S$ and six labels $D\subseteq[0,S]$ that are Sidon with doubles. Write $(p,a)$ for the site at position $p$ and label $a$, with coordinate $\omega+\sigma p+a$ relative to the block shift. Take $x=(p,a)$ and $y=(q,b)$ with $p<q$. Then $x<y$ regardless of the order of the labels. The initial load counts additive **four-element sets** containing $x,y$, before any refinement. [MONO, Lemma 1](DENSITY4_NOH6_MONO.md#lemma-1-proved-on-paper)

For $g=q-p$ and $s=p+q$, put

$$
\begin{aligned}
N_g &= \#\{r\in Q:r+g\in Q\},\\
B_s &= \#\{(r,t)\in Q^2:r<t,\ r+t=s\},\\
m_s &= [s\text{ even and }s/2\in Q],\\
E_{p,q} &= [p-g\in Q]+[q+g\in Q].
\end{aligned}
$$

The last column gives $F_j(x,y)$, the number of completions by two wheel sites of pool $j$.

| Labels | Remaining pair at distance $y-x$ | Remaining pair at sum $x+y$ | $F_j(x,y)$ |
|---|---:|---:|---:|
| $a\ne b$ | $N_g-1$ | $2B_s-1+m_s$ | $N_g+2B_s+m_s-2$ |
| $a=b$ | $6N_g-1-E_{p,q}$ | $B_s-1$ | $6N_g+B_s-2-E_{p,q}$ |

**Difference column.** Order the remaining sites $u<v$. For $v-u=y-x$, write $u=(r,c)$, $v=(t,d)$. The equation gives $\sigma(t-r-g)=(b-a)-(d-c)$. The right-hand side has magnitude at most $2S<\sigma$, so $t-r=g$ and $d-c=b-a$. When $a\ne b$, this nonzero signed difference determines $(c,d)=(a,b)$ by the Sidon property. Of the $N_g$ position pairs, only $(p,q)$ then uses a fixed site. When $a=b$, each position pair allows six choices of common label. Only label $a$ can meet a fixed site. Delete $(p,q)$ once, and also $(p-g,p)$ and $(q,q+g)$ when present.

**Sum column.** For $u+v=x+y$, the same separation gives $r+t=s$ and $c+d=a+b$. Uniqueness of label sums with doubles fixes the unordered label multiset. For $a\ne b$, each of the $B_s$ distinct-position pairs admits two assignments. Of the two assignments on $(p,q)$, one is the original pair and the swapped assignment is disjoint. No other distinct-position pair of sum $s$ can use $p$ or $q$. If $s/2$ is a position, its row gives one additional unordered pair with labels $a,b$. For $a=b$ there is just one assignment on distinct positions, and a midpoint row would repeat a site. Deleting the original pair leaves $B_s-1$ choices.

Every equal-sum partition of a four-set gives one of the two columns. A remaining pair with both the specified sum and the specified positive difference would be $(u,v)=(x,y)$, already deleted. Hence the columns add.

**Consequence of the midpoint rule for unequal labels.** Let $A(v)$ count unordered nonconstant three-term progressions centred at $v$. Write $C=\{r\in Q:s-r\in Q\}$, so $|C|=2B_s+m_s$, and $I=\{r\in Q:r+g\in Q\}$, so $|I|=N_g$. If $r\in I\cap C$, the two positions $r+g$ and $s-r$ sum to $2q$. The ordered pair determines $r$ and has at most $1+2A(q)$ possibilities, including $(q,q)$. Inclusion–exclusion inside $Q$ yields $N_g+|C|\le w+1+2A(q)$. Using gap ends $\{r\in Q:r-g\in Q\}$ gives the same bound with $A(p)$, since $(r-g)+(s-r)=2p$. The unequal-label formula therefore gives

$$
F_j(x,y)\le w-1+2\min\{A(p),A(q)\}.
$$

Under the midpoint rule, $A(v)\le1$. Hence an unequal-label pair has wheel-only load at most $w+1=T-2$ for $h=3$. It needs at least two region or mixed completions to reach $T$, and at least four if either endpoint centres no progression.

## Region sites and other pools [proved on paper]

Let $\delta=y-x$. In pool $i$, let $R_i(\delta)$ count unordered pairs of region sites (marks or helpers) at distance $\delta$. Let $U_i(\delta)$ count pairs consisting of one wheel site and one region site at that distance. Under NOH6's slot, position and block rules, the **full** initial load is

$$
F_j(x,y)+\sum_i R_i(\delta)+\sum_{i\ne j}U_i(\delta).
$$

To see which terms survive, use the coordinates before the block shift. In pool $j$ the region lies in $[0,\rho]$ and the wheel in $[\omega,\omega+W]$, with $W=\sigma\max Q+S$ and $\omega=\max(W,\rho)+\rho+1$. Any wheel–region distance exceeds $W\ge\delta$, so $U_j(\delta)=0$. The sum of a region site with any site of $j$ is at most $\rho+\omega+W<2\omega\le x+y$ in local coordinates. Thus the only completions in $j$ involving its region are the $R_j(\delta)$ difference matches. [SPLIT, “The exact load”](DENSITY4_NOH6_SPLIT.md#the-exact-load-proved-on-paper)

For a completion meeting another block, spacing by more than twice the maximum block width forces equality of the sums of block indices on the two sides. Those indices are Sidon with doubles. As $x,y$ lie in block $j$, such a partition must put one of them on each side and the other two sites in a single block $i\ne j$. Those two sites complete exactly when their distance is $\delta$. NOH6 excludes every wheel–wheel difference match in $i$, leaving $R_i(\delta)$ and $U_i(\delta)$. Each match gives a distinct four-set. [DENSITY3, Lemma 1](DENSITY3.md#block-layouts), [NOH6, Theorem 1(b)](DENSITY4_NOH6.md#theorem-1-proved-on-paper), [WR, Lemmas A1 and B1](DENSITY4_WR.md)

## A pair above threshold [proved on paper]

Use the ordinary $L=6$ row, $h=3$, $w=33$, $k=2$, $P=4608$ and NOH6's initial primes 37 and 41. Each pool must have distinct residues modulo the **other** prime $\ell$. The following table gives 17 starts in each pool, in order of residues $0,2,\ldots,32$ modulo $\ell$. Use the first 16 starts as adjacent pairs $\{t,t+1\}$ and the last as a singleton.

| Pool | $\ell$ | Starts for the 16 pairs | Singleton |
|---|---:|---|---:|
| 0 | 41 | 0, 84, 2997, 252, 90, 2511, 12, 1080, 2271, 756, 840, 2277, 270, 108, 1053, 30 | 360 |
| 1 | 37 | 0, 39, 2187, 117, 822, 84, 12, 273, 90, 351, 279, 984, 246, 729, 324, 30 | 846 |

Every position is below $P$, and the residues used are precisely $0,\ldots,32$. All starts have ternary digits in $\{0,1\}$ and units digit zero. Adding one preserves the digit restriction. In any equality $r+t=2u$ of such positions there are no ternary carries. Every digit of $2u$ is 0 or 2, forcing the corresponding digits of $r,t$ to agree. Thus the positions are progression-free and satisfy the midpoint rule. They form an admissible choice for the position draw with any legal rulers and regions.

In pool 0 take positions $(p,q)=(0,1)$ and the same label zero. The 16 adjacent pairs give $N_1=16$ since all starts are multiples of three and the singleton has no successor. Also $B_1=1$ and $E_{0,1}=0$. The formula gives $6\cdot16+1-2=95$ before adding any region terms, already 59 above threshold.

**[exact computation]** With the seed-1 rulers and regions and these deterministic positions, the sites are 12,433,049 and 12,437,082. The four-set index gives a full load of 95, all from wheel sites of pool 0. The five seeded position draws per row are checked below. [Witness log](density4_noh6_twopos.log)

## Seeded layouts [exact computation]

The checker uses the unchanged NOH6 host constructor with MONO's midpoint draw and the seven values of $P$ from the accepted random-layout log. For each seed 1 through 5 it checks every one of the $36k\binom w2$ pairs. It counts position sums and gaps from the rows, and region and mixed differences from the sites. It then compares the resulting load of each pair with its list of four-sets in the existing BlockRefiner index. Whenever the formula predicts a region or mixed completion, it also checks the three counts separately against the site types in that list. [Checker](density4_noh6_twopos.py), [full per-seed output](density4_noh6_twopos.log)

All 8,335,440 comparisons agreed with the index. The full load stayed below threshold on every seeded pair. The margin is $T$ minus the largest full load across the five seeds.

| $L$ | $k$ | $P$ | Pairs per seed | Max full load by seed 1–5 | Max for unequal labels | $T$ | Margin |
|---:|---:|---:|---:|---|---:|---:|---:|
| 6 | 2 | 4,608 | 38,016 | 17, 17, 17, 24, 17 | 5 | 36 | 12 |
| 6 | 4 | 9,216 | 76,032 | 17, 18, 18, 17, 12 | 6 | 36 | 18 |
| 6 | 8 | 9,216 | 152,064 | 18, 17, 17, 12, 17 | 7 | 36 | 18 |
| 8 | 2 | 65,536 | 131,760 | 12, 17, 12, 18, 17 | 5 | 64 | 46 |
| 8 | 4 | 32,768 | 263,520 | 23, 23, 17, 18, 17 | 7 | 64 | 41 |
| 10 | 2 | 51,200 | 335,232 | 23, 23, 23, 18, 17 | 8 | 100 | 77 |
| 10 | 4 | 204,800 | 670,464 | 17, 17, 17, 17, 17 | 5 | 100 | 83 |

The seven seed-1 maxima also agree with the two-position loads reported in the earlier midpoint experiment. [MONO log, part 3](density4_noh6_mono.log)

## Reproduction

~~~sh
python3 -IB density4_noh6_twopos.py > replay.log
cmp replay.log density4_noh6_twopos.log
~~~

The full replay took 9 min 57 s on the shared host and peaked at 264,736 KiB RSS. Its standard output reproduced the checked-in log byte for byte (SHA-256 `d50ba10f7d1f537d97323b2330d199a50ef6ba9e4abefa1ceb7ca12d9daf0033`).

**[open]** Which further restrictions control all initial loads while retaining the required host size is open. These results concern two-position pairs before refinement. BOUND P6, on linearly many isolated non-h-perfect atoms in terminal graphs, remains open.

## Erdős #530 background

For the largest Sidon subset guaranteed in an arbitrary $n$-point set, Phal–Gemini give an upper coefficient strictly below one. Bailleul–Riblet obtained the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the offline sources is the 3 October 2026 sidon-palomar report. Park gives a later proof. External literature beyond the supplied copies was unavailable. [Phal–Gemini, main theorem](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
