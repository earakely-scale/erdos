# Removing cross-pool region completions of same-position wheel pairs

**[Proved on paper]** A region can be stretched while preserving each marked edge length. There is an integer stretch factor that makes every region distance up to the largest ruler diameter a marked edge length of its own pool. Since the pools have disjoint ruler differences, the cross-pool region term in the same-position load is then zero. With at least two positions per pool, three helpers per record and the midpoint rule, every such pair has load at most $T-1$.

## The region rule [proved on paper]

Start with a NOH6 host with at least two positions per pool. Write $D_i$ for pool $i$'s label ruler, $S_i=\max D_i$ and $S_*=\max_i S_i$. In pool-local coordinates a record of edge length $d$ has left mark $u$, right mark $u+d$ and sites
$$
u-s_i B_a,\qquad u+d+s_i B_a\qquad (0\le a\le h).
$$
Here $s_i=S_i+1$, $0=B_0<\cdots<B_h$, and $1\le d\le S_i$. Write each site as $t+z$, with $(t,z)=(u-s_iB_a,0)$ on the left and $(u+s_iB_a,d)$ on the right. For an integer $g\ge1$, replace it by $gt+z$. Thus the marks become $gu,gu+d$, and each symmetric helper pair still has the same sum as its marks. Use one $g$ for the entire host. Keep the wheel rulers, slots, positions and block indices, and recompute the wheel offsets and block spacing by the NOH6 formulas below. [DENSITY4_WR, §3, record coordinates](DENSITY4_WR.md)

In the sorted original region, the $t$'s are increasing except for the two consecutive marks of a record, which share $t=u$. Indeed, within a record the offsets are ordered on each side of $u$. Across records the occupied intervals, including the intervals of $t$ values, are disjoint and ordered by record index. For adjacent sites $(t,z),(t',z')$ with $t'>t$, their new gap exceeds $S_*$ exactly when
$$
 g\ \ge\ 1+\left\lfloor\frac{S_*+z-z'}{t'-t}\right\rfloor.
$$
Take $g_0$ to be the maximum of 1 and these lower bounds over all pools. Starting at $g_0$, use the first integer $g$ for which all positive distances between two mark endpoints in the same pool are distinct across the combined list of such pairs from all pools. This last test preserves the Sidon target, including sums with a repeated site. It examines only the twenty mark endpoints in each pool.

**Existence.** The choice $G=2S_*+1$ clears every required gap since $t'-t\ge1$ and $z'-z\ge-S_*$. Every tested mark distance at scale $G$ is $G\Delta t+\Delta z$ in the original positive orientation. An equality between two tested distances forces both $\Delta t$ and $\Delta z$ to agree, because the two values of $\Delta z$ differ by at most $2S_*<G$. The distances at scale 1 would then also agree. The original target is Sidon, so they come from the same pair. Thus $1\le g_0\le g\le2S_*+1$. If the old adjacent gaps already pass, $g=1$.

**Target after placement.** The block spacing exceeds twice the largest local width. Any equal sum of two target sites therefore gives an equality of sums of block indices, and the indices are Sidon with doubles. The two multisets of indices coincide. In one pool, a nontrivial equal-sum identity gives a repeated positive mark distance. With two different pools it gives a common positive mark distance in both pools. The mark test excludes both possibilities. [DENSITY3, Block layouts, Lemma 1](DENSITY3.md#block-layouts)

## Same-position loads [proved on paper]

For a positive integer $e\le S_*$, let $R_i(e)$ count unordered pairs of region sites in pool $i$ at distance $e$. The two marks in each record stay $d$ apart. Every other pair spans at least one adjacent gap with distinct $t$'s, now larger than $S_*$. Within a pool the ten edge lengths are distinct because the six labels are Sidon with doubles. Consequently
$$
 R_i(e)=[e\text{ is a wheel-edge length in pool }i].
$$
For a same-position pair $x<y$ in pool $j$, $e=y-x$ is a positive difference of $D_j$. The positive difference sets of distinct NOH6 rulers are disjoint. This proves $\sum_{i\ne j}R_i(e)=0$ for every such pair, including non-edge label pairs. [DENSITY4_NOH6, The rule](DENSITY4_NOH6.md#the-rule)

For completeness, let $W_i=\sigma_i\max(\mathrm{pos}_i)+S_i$ and let $\rho_i'$ be the new region bound. The new wheel begins at offset $\omega_i'=\max(W_i,\rho_i')+\rho_i'+1$. Any wheel–region distance is greater than $W_i$. With at least two nonnegative positions per pool, $W_i\ge\sigma_i>S_*$, so such a difference cannot be $e$. In pool $j$, a sum using a region site is at most $\rho_j'+\omega_j'+W_j<2\omega_j'$, below $x+y$ in local coordinates. Across pools, the block-index argument forces the other two sites into one other pool at distance $e$. NOH6 Theorem 1(b) excludes two wheel sites there, and the two region and mixed cases were just excluded. Within pool $j$ the wheel-only count is MONO Lemma 1, since the wheel was translated rigidly. This gives the full initial load
$$
 (w-1)+2A_j(p)+[e\text{ is a wheel-edge length in }j],
$$
where $A_j(p)$ counts unordered pairs of distinct positions with midpoint $p$. For $h=3$, $T=w+3$, the midpoint rule $A_j(p)\le1$ gives the claimed bound. [SPLIT, The exact load](DENSITY4_NOH6_SPLIT.md#the-exact-load-proved-on-paper), [MONO, Lemma 1](DENSITY4_NOH6_MONO.md#lemma-1-proved-on-paper)

## Cost [proved on paper]

Let $A_i$ be the original record index set, $b_i=S_i+2s_iB_h$ and $r_i=2b_i+1$. The old record starts are $r_i a$ for $a\in A_i$. The new starts are $g r_i a$ and the width bound for one record is $b_i'=S_i+2g s_iB_h$. In particular $g r_i\ge2b_i'+1$, preserving the inter-record separation. The old bound $\rho_i=r_i\max A_i+b_i$ becomes
$$
 \rho_i'=g r_i\max A_i+b_i'=g(\rho_i-S_i)+S_i.
$$
No extra position slots are needed, so $P'=P$. The local width is $U_i'=W_i+\omega_i'$ since the last label of the last wheel row occupies that endpoint. For the original block indices $a_i$, the block spacing and largest occupied site are exactly
$$
 R'=2\max_i U_i'+1,\qquad M'=\max_i(1+R'a_i+U_i').
$$
All offsets are nonnegative and $\rho_i\le\rho_i'\le g\rho_i$. Substitution into the two maxima gives $M\le M'\le gM$, where $M$ is the original midpoint host at the same seed and $P$. Thus $P'/M'=(P/M)(M/M')$, and the density ratio for the same number of wheels is multiplied by $(M/M')^{1/3}$. The table below uses the exact endpoints.

## Replay [exact computation]

The checker imports the NOH6 generator, MONO midpoint draw and SPLIT region-distance counter. At scale 1 it verifies the entire reconstructed host, including every coordinate, against the generator. At the selected scale it recovers the original region bound from the final occupied wheel site in each pool to check the cost formula. It also checks local widths, the occupied maximum, the Sidon target and every short region-distance multiplicity. It compares the load formula with the independent four-set index on all $15kw$ same-position pairs in each layout. A layout is accepted if the full initial-load test passes and lex replay certifies the wheels, queries the intended marks and finishes below the end vertex-load threshold. [Checker](density4_noh6_region.py), [replay log](density4_noh6_region.log)

Across the 70 fixed-$P$ layouts, the formula matched all 211,500 indexed pair loads. Every layout attained $T-1$ on a same-position pair. The full acceptance test passed on 69 layouts. The increase in $M$ is relative to the original midpoint host with identical seed, positions and rulers.

| $L$ | $k$ | $P$ | Same-position pairs checked | Max load / $T$ | Accepted seeds | Largest increase in $M$ |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 2 | 4,608 | 9,900 | 35 / 36 | 10 / 10 | 0 |
| 6 | 4 | 9,216 | 19,800 | 35 / 36 | 10 / 10 | 0 |
| 6 | 8 | 9,216 | 39,600 | 35 / 36 | 9 / 10 | 4.276% |
| 8 | 2 | 65,536 | 18,300 | 63 / 64 | 10 / 10 | 0 |
| 8 | 4 | 32,768 | 36,600 | 63 / 64 | 10 / 10 | 0 |
| 10 | 2 | 51,200 | 29,100 | 99 / 100 | 10 / 10 | 0 |
| 10 | 4 | 204,800 | 58,200 | 99 / 100 | 10 / 10 | 0 |

Only the eight-pool layouts needed a stretch. Seeds 3, 7, 9 and 10 each had 33 same-position pairs with positive cross-pool region load before stretching. All 132 lost that contribution. Seed 7 still failed the initial test on 40 other unmarked pairs. The six other eight-pool seeds already had zero cross-pool region loads on these pairs, but the stronger adjacent-gap condition also excludes short distances that belong to no ruler. The largest $M$ increase occurred at seed 2, from 305,599,823,304 to 318,666,129,656 with $g=9$.

At the separate SPLIT counterexample parameters $(L,k,P,\mathrm{seed})=(6,8,4608,7)$, the midpoint host has the same rulers and records as the counterexample. Its 33 affected pairs lose their cross-pool contribution at $g=2$. In particular the old difference 300 between the two same-side helpers of pool 0 becomes 600. The new maximum over all 3,960 same-position pairs is 35, and lex replay passes with end vertex load 174 below 216. Here $M$ increases from 160,491,164,103 to 161,906,236,300.

From this directory, the following commands replay the seven ordinary rows at the values of $P$ in `density4_random.log`, with $h=3$ and seeds 1–10, followed by the SPLIT witness parameters. The verdict uses the same acceptance test as NOH6 at fixed $P$. The per-seed lines give both host endpoints, the number of same-position pairs with a positive cross-pool region term before stretching, the number checked after stretching, and the maximum same-position load against $T$.

```sh
python3 -IB density4_noh6_region.py > replay.log
cmp replay.log density4_noh6_region.log
```

The full replay took 809.18 seconds and peaked at 321,588 KiB RSS. Its output matched the saved log byte for byte.

## Scope [open]

A general criterion for the remaining initial pair loads and lex acceptance across seeds remains open. The BOUND P6 question asks whether terminal graphs can carry linearly many isolated non-h-perfect atoms. The same-position bound settles one of its initial-load conditions. For the forty seed-7 failures above, separating two pools' same-side helper distances gives a passing initial test at the same $M$ on seeds 1–10. [Pair list, proof and full initial replay](DENSITY4_NOH6_SEED7.md)

**Background [proved on paper in the cited sources].** For the size of a guaranteed Sidon subset, Phal–Gemini give an upper coefficient below one. Bailleul–Riblet prove a lower coefficient of $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the available references is the October 2026 sidon-palomar report. Park also proves that lower bound. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
