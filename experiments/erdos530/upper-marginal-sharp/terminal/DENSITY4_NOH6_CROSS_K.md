# Cross-pool region loads at sixteen pools

**[exact computation]** At $L=6$ the cross-pool region term is positive on all 30 sixteen-pool hosts. It is positive on 9 of the 30 eight-pool hosts and on none at two or four pools. At eight pools every seed already has a pair with ruler-span ratio at least ten. At sixteen pools each seed has 10 to 16 such ordered pairs, and altogether 97 of the 385 pairs actually fire.

| Pools | Seeds with cross $>0$ | Positive wheel pairs | Max cross | NOH6 seeds $\ge T$ | +mid seeds $\ge T$ | Of those via cross | +mid max load $-T$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 0/30 | 0 | 0 | 3/30 | 0/30 | 0 | −1 |
| 4 | 0/30 | 0 | 0 | 3/30 | 0/30 | 0 | −1 |
| 8 | 9/30 | 330 | 20 | 13/30 | 6/30 | 6 | +19 |
| 16 | 30/30 | 3,630 | 20 | 30/30 | 29/30 | 29 | +19 |

The fraction of all same-position wheel pairs with a positive term rose from $330/118800=1/360$ at eight pools to $3630/237600=11/720$ at sixteen pools under either rule. Seed 19 is the sole sixteen-pool host whose midpoint-rule maximum stays below $T=36$. It has 66 positive wheel pairs, maximum cross term 2 and maximum load 35. Seed 15 has 33 positive wheel pairs, each with cross term 1, a value absent from the earlier survey. All 120 sampled hosts satisfy the width hypothesis for every ordered pool pair under both rules. [Per-seed results](density4_noh6_cross_k.log)

| Pools | Range of $S_{\max}/S_{\min}$ | Ordered pairs passing the ratio test per seed | Firing / passing pairs over 30 seeds |
|---:|---:|---:|---:|
| 2 | $51/31$ to $75/26$ | 0 | 0 of 0 |
| 4 | $148/31$ to $183/22$ | 0 | 0 of 0 |
| 8 | $111/10$ to $377/25$ | 1–3 | 9 of 58 |
| 16 | $109/5$ to $263/7$ | 10–16 | 97 of 385 |

Grouping the eight-pool seeds by the number of passing ordered pairs gives positive terms on 1/9 seeds with one passing pair, 5/14 with two and 3/7 with three. At sixteen pools every observed group contains only positive seeds. The pool-pair counts distinguish the frequency of having a match somewhere in a host from the frequency of a match in one eligible pool pair. [Counts by group and seed](density4_noh6_cross_k.log)

## What is counted

At level $L=6$ take $h=3$, so $w=33$ positions per pool and load threshold $T=36$. For two wheel sites at the same position $p$ in pool $j$, write $e$ for their label difference. The initial load is
$$
(w-1)+2A_j(p)+[e\text{ is a wheel-edge length}]+\sum_{i\ne j}R_i(e).
$$
Here $A_j(p)$ counts three-term progressions of positions centred at $p$ and $R_i(e)$ counts unordered pairs of region sites in pool $i$ at distance $e$. The midpoint rule enforces $A_j(p)\le1$, so a load of at least 36 under that rule requires a positive cross-pool term. A match for one label pair contributes 33 positive wheel pairs, one per position. [Load formula](DENSITY4_NOH6_SPLIT.md#the-exact-load-proved-on-paper), [closed form for the region term](DENSITY4_NOH6_CROSS.md)

For each seed, write $S_i$ for the largest of the six labels of pool $i$. We count **ordered pool pairs** $(i,j)$, reading from the region in $i$ to the wheel in $j$. A pair passes the ratio test when $S_j\ge10S_i$. It fires when $R_i(e)>0$ for some wheel-label difference $e$ of $j$. Under the width hypothesis $S_j<69(S_i+1)$, a same-side match needs $e\ge10(S_i+1)$ and an across-side match needs $e\ge1+11(S_i+1)$. Thus passing the ratio test is necessary. Even a large enough span leaves an exact integer equality to satisfy. [CROSS, Lemma 1](DENSITY4_NOH6_CROSS.md#lemma-1-closed-form-for-r_ie-proved-on-paper)

## Sampling and reproduction [exact computation]

The survey uses the accepted RANDOM range for $k=2$ ($P=4608$) and for $k=4,8$ ($P=9216$). At $k=16$ it uses REGION_K's $P=9216$. In RANDOM's published seed-1 search at $h=3$, all smaller grid values ($576,1152,2304,4608$) failed the initial test, as did $9216$. Thus $9216$ is a comparison range at $k=16$. [RANDOM log](density4_random.log), [CHEAP_K's measured cutoff](DENSITY4_CHEAP_K.md), [REGION_K](DENSITY4_NOH6_REGION_K.md)

The pilot at $k=16$, seed 1, used the unchanged CROSS builder and survey. The original NOH6 build took 104.79 s and its survey took 0.053 s, with peak RSS 23,040 KiB through that survey. Building the midpoint host with the same cached pools took 1.17 s and its survey took 0.052 s. The entire pilot took 106.29 s and peaked at 27,120 KiB. Both rules gave 132 positive wheel pairs, maximum cross term 20 and maximum load 55. At perfect two-worker scaling, 30 seeds at the pilot cost would take 26.6 minutes at $k=16$. Shared-machine timings can be much longer. Even charging a further 30 seeds at $k=32$ the same cost would take another 26.6 minutes, before the smaller rows and verification. The $k=32$ survey remains **[open]**.

The driver builds both hosts on each seed with CROSS, checks that their labels and per-pool region-difference counts agree, and verifies the fifteen disjoint differences per pool. CROSS checks Lemma 1 against direct region counts on all $15kw$ same-position pairs when its width hypothesis holds. For a host with width exceptions, the driver instead evaluates the load formula with direct region counts throughout and lists the exceptional ordered pairs. Each row of the log gives the exact ratio as the two unreduced spans, the ordered-pair counts, the number of positive wheel pairs, the maxima and the width exceptions. The row summary uses the columns of the original CROSS survey. [Driver](density4_noh6_cross_k.py), [per-seed log](density4_noh6_cross_k.log)

Run from this directory. With no arguments the script selects all four rows and seeds 1 through 30. For an individual pilot, append the pool count and seed, for example `16 1`. The output order is fixed across worker counts. Build and survey timings go to standard error.

```sh
NPROC=2 python3 -IB density4_noh6_cross_k.py > replay.log
cmp replay.log density4_noh6_cross_k.log
```

The recorded 120-seed table was generated with the same host builder and survey, using a separate implementation of the two rejection samplers as a cross-check. It consumes the words from CPython's seeded `Random` in the order used by `sample`, tests the proposed rulers and region placements by distinct positive differences, and leaves the position rules unchanged. This full run took 584.43 s with one worker and peaked at 28,344 KiB. The reproduction command above uses the original implementations of both samplers. All common per-seed load fields for $k=2,4,8$ agree with the earlier CROSS log. The extremal spans and positive wheel-pair counts for the first ten seeds at $k=16$ also agree with REGION_K. [CROSS log](density4_noh6_cross.log), [REGION_K log](density4_noh6_region_k.log)

A second enumeration compared unordered pair sums on the candidate rulers. For each first admissible candidate it ran the original Python label sampler from the state immediately before that proposal and checked both the returned ruler and the following RNG state. It used the original region sampler on all smaller rows and the first eight sixteen-pool seeds. On seeds 9–30 at sixteen pools it checked the region proposals by pair sums and repeated the successful draw with CPython. The resulting 120 seed rows, four summaries and four frequency tables reproduced the archived log byte for byte.

The unaccelerated sixteen-pool replay with two workers reached both rules on seeds 1–12 before its 49-minute limit on this shared machine. The largest reported worker high-water mark was 27,576 KiB. A separate run of the supplied command on seed 19 reproduced its row exactly, including the midpoint maximum of 35. The seed argument allows a long row to be checked in parts.

As a separate check on seed 1 at $k=16$, the full four-set index gave the same loads on all 7,920 wheel pairs under each rule. Reading the two completing sites from the index recovered exactly three firing ordered pairs, $(0,7),(0,8),(1,14)$, with pool indices starting at zero.

## Ruler growth

**[paper proof] Deterministic bounds.** Put $R=S_{\max}/S_{\min}$. The $k$ rulers use $15k$ distinct positive differences in $[1,S_{\max}]$, so $R\ge15k/S_{\min}$. In particular, if the first ruler is found at the initial cap 31 then $R\ge15k/31$. Each pool starts at cap 31 and raises the cap by eight after every 20,000 unsuccessful draws. The difference rule alone puts no finite upper bound on $R$ as a function of $k$, even at $k=2$. For example, take the first ruler $D=(0,1,4,10,12,17)$, whose fifteen positive differences are distinct. As candidate draws in the second pool, the set $(0,1,2,3,4,5)$ can keep failing for any finite number of cap increases. At a sufficiently large cap, $mD$ is admissible for any prescribed integer $m>17$: its least difference is $m$ and the largest earlier difference is 17. These are possible sample outcomes, with no claim about the existence of a particular Python seed. [Label sampler](density4_random.py), [earlier packing bound](DENSITY4_NOH6_REGION_K.md#the-gap-scale-proved-on-paper)

Conversely, arbitrarily many pools can have ratios arbitrarily close to one under the disjoint-difference rule. Use $(M+i)D$ for $0\le i<k$ with $M>17k$. For each positive difference $d$ of $D$, the differences obtained across these pools lie in $[dM,d(M+k-1)]$. This interval ends before $(d+1)M$, and within the interval the $k$ values are distinct. These rulers therefore meet the rule, while $R=1+(k-1)/M$. This also shows why a distributional assumption is needed for a growth law.

**[paper proof] Linear growth in expectation under independent uniform draws.** Model each call to sample five distinct nonzero labels by a fresh uniform sample without replacement. This is a probability model for the rejection sampler. It makes no distributional assumption about the 30 fixed Python seeds in the table.

Suppose the previously used set has $u$ forbidden positive differences. Expose the candidate ruler one label at a time, starting with 0. Given a valid prefix with $r$ labels ($1\le r\le5$), the next label at cap $C$ is uniform over $C-(r-1)$ integers. To keep the enlarged prefix valid, exclude the following choices:

* For each old label $x$ and each forbidden or prefix difference $d$, exclude $x\pm d$. At most $2r(u+\binom r2)$ choices are lost.
* Two new distances to distinct old labels can coincide only at their midpoint. This loses at most $\binom r2$ further choices.

These exclusions cover the first failure: all positive differences must be distinct and disjoint from the previously used ones. Distinct positive differences are equivalent here to distinct unordered pair sums including doubles, by transposing a repeated sum or a repeated difference. Summing the five conditional upper bounds gives
$$
\Pr(\text{candidate rejected})\le
\frac{\sum_{r=1}^5[2ru+(2r+1)\binom r2]}{C-4}
=\frac{30u+190}{C-4}.
$$

Let $C_k$ be the first cap in $31,39,47,\ldots$ at least $4+2(450(k-1)+190)$. Since $u\le15(k-1)$, every trial at this or a higher cap succeeds with probability at least $1/2$, conditionally on the previous pools. If some returned span exceeds $C_k+8t$, its pool must have failed all 20,000 trials at each of $t+1$ caps starting at $C_k$. Thus for every integer $t\ge0$,
$$
\Pr(S_{\max}>C_k+8t)\le \min\{1,\ k\,2^{-20000(t+1)}\}.
$$
Summing this tail in blocks of eight gives $\mathbb E S_{\max}\le C_k+O(1+\log k)=O(k)$: after $\lceil\log_2(k)/20000\rceil$ blocks the remaining bound is a geometric series. Every ruler uses fifteen positive differences, so $S_{\min}\ge15$ and $\mathbb E R=O(k)$.

For the reverse bound, apply the one-pool estimate to the first ruler: $C_1=391$, and with probability at least $1-2^{-20000}$ its span is at most 391. On this event $R\ge15k/391$, which gives $\mathbb E R=\Theta(k)$. This expectation concerns spans only. The probability of hitting a particular foreign region difference as $k$ grows remains **[open]**.

## Scope

The survey concerns initial loads in these sampled layouts. Whether a terminal graph can contain linearly many isolated non-h-perfect atoms remains **[open]**. For context on Erdős #530 itself, Phal–Gemini give an upper coefficient strictly below one. Bailleul–Riblet give the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the available sources is the October 2026 sidon-palomar report. Park later proved the same lower coefficient. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
