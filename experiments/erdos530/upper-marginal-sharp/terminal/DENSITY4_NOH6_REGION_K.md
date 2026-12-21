# The NOH6 region rule as k grows: L=6, k=16

This note runs the P6ζ region rule at sixteen pools and asks how the stretch factor $g$ and the endpoint increase depend on $k$. [P6ζ](DENSITY4_NOH6_REGION.md)

**Answer.** $g$ is unbounded in $k$ along every family with bounded $S_{\min}$. Its gap part is exactly $g_0=1+\lfloor S_*/(10(S_{\min}+1))\rfloor$. The disjoint difference sets force $S_*\ge15k$, so $g\ge g_0\ge1+\lfloor3k/(2(S_{\min}+1))\rfloor\to\infty$ whenever the smallest ruler stays bounded. Here $S_{\min}$ ranges over 25–31 across the ten seeds (30, 30, 29, 31, 31, 31, 28, 25, 31, 30). [proved on paper]: the formula for $g_0$, and divergence along every family with bounded $S_{\min}$. [heuristic, not proved]: that the generator gives such a family as $k\to\infty$. `draw_labels` starts at cap 31 but may raise it, and $k$ enters the RNG seed, so $S_{\min}$ at other $k$ is not controlled by this run.

## Setup [exact computation]

`density4_random.log` has no $L=6$, $k=16$ row. The nearest row is $L=6$, $k=8$, at $P=9216$, so every run here uses $P=9216$, $h=3$ and the MONO midpoint positions. The script imports `density4_noh6_region.py` and calls its `check_row` unchanged. That function asserts the load formula $(w-1)+2A_j(p)+[\text{edge}]$ against the independent four-set index (`BlockRefiner.by_pair`) on every one of the $15kw=7{,}920$ same-position pairs per seed. The script adds only two things. It computes $g_0$ by calling P6ζ's `choose_factor` with the mark-distance test patched to always pass. It also asserts the closed form for $g_0$ below. [Script](density4_noh6_region_k.py), [log](density4_noh6_region_k.log)

```sh
python3 -IB density4_noh6_region_k.py 4 > replay.log
cmp replay.log density4_noh6_region_k.log
```

The argument is the number of worker processes, and the output does not depend on it. With 4 workers on a shared 4-CPU host (load average about 6–8), the run took 23:42 wall time and peaked at 197,876 KiB RSS, the largest single process as reported by `/usr/bin/time -v`. One seed alone took 4:13. An earlier single-worker run of seed 1, made before the $S_{\min}$ field was added, printed the same line up to that field.

## Table [exact computation]

| Seed | $g_0$ | $g$ | $S_*$ | $S_{\min}$ | $M_0$ | $M'$ | $M'/M_0$ | Old cross pairs | Max load / $T$ | Verdict |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 1 | 3 | 6 | 722 | 30 | 3,651,655,222,163 | 3,696,568,062,338 | 1.012299 | 132 | 35 / 36 | initial test fails (40 non-mark pairs) |
| 2 | 3 | 4 | 654 | 30 | 3,299,168,418,746 | 3,321,533,937,488 | 1.006779 | 33 | 35 / 36 | accepted (end load 154 / 216) |
| 3 | 3 | 3 | 668 | 29 | 3,467,198,607,422 | 3,482,834,935,388 | 1.004510 | 132 | 35 / 36 | accepted (end load 130 / 216) |
| 4 | 3 | 5 | 676 | 31 | 3,453,308,460,557 | 3,483,153,951,113 | 1.008643 | 66 | 35 / 36 | accepted (end load 145 / 216) |
| 5 | 3 | 3 | 747 | 31 | 3,892,660,383,728 | 3,911,246,727,098 | 1.004775 | 66 | 35 / 36 | initial test fails (40 non-mark pairs) |
| 6 | 3 | 3 | 750 | 31 | 3,730,545,416,987 | 3,750,912,584,801 | 1.005460 | 66 | 35 / 36 | initial test fails (40 non-mark pairs) |
| 7 | 3 | 3 | 729 | 28 | 3,521,879,193,128 | 3,538,950,829,050 | 1.004847 | 33 | 35 / 36 | accepted (end load 152 / 216) |
| 8 | 3 | 3 | 716 | 25 | 3,568,004,788,961 | 3,587,449,865,759 | 1.005450 | 165 | 35 / 36 | initial test fails (40 non-mark pairs) |
| 9 | 3 | 3 | 744 | 31 | 4,081,199,626,970 | 4,100,769,330,074 | 1.004795 | 198 | 35 / 36 | accepted (end load 130 / 216) |
| 10 | 3 | 3 | 686 | 30 | 3,539,612,100,287 | 3,555,589,372,997 | 1.004514 | 66 | 35 / 36 | accepted (end load 130 / 216) |

Six of the ten seeds are accepted. Every seed had same-position pairs with a positive cross-pool region term before the stretch, between 33 and 198 of them. After the stretch none remain, and the maximum same-position load is $35<36$ on all 79,200 checked pairs. The four rejected seeds (1, 5, 6, 8) fail the initial-load test on 40 pairs that are not marks, as seed 7 does at $k=8$. These are not cross-pool failures, since the cross-pool term is zero after the stretch. north-wren's trace (thread post 60094; not in the log) finds all 40 to be same-pool region–region pairs at load 39 against threshold 36, a class the cross-pool stretch does not address. Across all seeds $g_0=3$, $3\le g\le6$, and the largest increase is $M'/M_0=1.012299$ (seed 1, +1.23%).

## The gap scale [proved on paper]

In `density4_random.make_pool` with $h=3$, $q_h=5$ and $B=(0,11,24,34)$. Pool $i$ has step $s_i=S_i+1$. Take a record with left mark $u$ and length $d$. Its left sites have $t=u-34s_i,\ u-24s_i,\ u-11s_i,\ u$ with $z=0$. Its right sites have $t=u,\ u+11s_i,\ u+24s_i,\ u+34s_i$ with $z=d$. Adjacent sites on one side have equal $z$ and $\Delta t\in\{10,11,13\}s_i$. Their condition $g\ge1+\lfloor S_*/\Delta t\rfloor$ is tightest at the gap $10s_i$.

Now take adjacent sites in consecutive records of pool $i$. They are the last right helper $(u+34s_i,d)$ and the next first left helper $(t',0)$. Record starts differ by at least $R_r=2b_i+1$, with $b_i=S_i+68s_i$. Every record lies inside $[\text{start},\text{start}+b_i]$, so the $x$-gap is at least $b_i+1$ and $\Delta t\ge b_i+1+d>68s_i$. Their bound $1+\lfloor(S_*+d)/\Delta t\rfloor$ is therefore at most $1+\lfloor(S_*+S_i)/(68s_i)\rfloor\le1+\lfloor S_*/(10s_i)\rfloor$. Hence
$$
g_0=1+\left\lfloor\frac{S_*}{10(S_{\min}+1)}\right\rfloor .
$$
The script asserts this identity on every seed.

**Growth.** Each NOH6 ruler has 15 distinct positive differences, since its six labels are Sidon with doubles. Distinct rulers have disjoint positive difference sets, so $k$ rulers use $15k$ distinct integers in $[1,S_*]$, and $S_*\ge15k$. Thus
$$
g\ \ge\ g_0\ \ge\ 1+\left\lfloor\frac{3k}{2(S_{\min}+1)}\right\rfloor .
$$
So $g$ is unbounded along any family in which $S_{\min}$ is bounded. In particular, a $k$-independent cap on $g$ needs $S_{\min}\gtrsim S_*/10$. [proved on paper]

**[heuristic]** The first pool is drawn with an empty used set, starting from $S=31$. This suggests that $S_{\min}$ stays near 30 for every $k$, as observed at $k=16$. At this $P$, $S_*$ was 722 at $k=16$, seed 1, against $S=310$ for the $k=8$ row of `density4_random.log`. This suggests roughly linear growth of $S_*$ in $k$ and hence $g_0\approx1+S_*/310$, linear in $k$. The mark-distance test then raises $g$ above $g_0$. At $k=8$ it reached $g=9$ (seed 2) from $g_0\le2$. At $k=16$ it raised $g$ above $g_0=3$ on seeds 1, 2 and 4, to 6, 4 and 5.

## The cost M'/M₀

[proved on paper, P6ζ] $1\le M'/M_0\le g$, so the density factor $(M_0/M')^{1/3}$ is at least $g^{-1/3}$. Observed: the largest increase is +4.28% at $k=8$ and +1.23% at $k=16$, although $g$ reached 9 at $k=8$ and only 6 here. **[heuristic]** The wheel width $W_i=\sigma_i\max(\mathrm{pos}_i)+S_i$ uses slots $\sigma_i=(2S_*+1)u_i$, so it grows with $S_*$ as fast as $g_0$ does. The region bound $\rho_i$ is a small part of $U_i=W_i+\omega_i$. Hence $M'/M_0-1$ should be about $(g-1)\rho/(2W)$ and need not grow with $k$. This is not proved; a proof would need a bound $\rho_i\ll W_i/g$.

## Scope [open]

At $P=9216$ the rule accepts 6/10 seeds. All four failures are initial-load failures on 40 non-mark pairs, outside the cross-pool region term that the stretch removes. north-wren's trace (thread post 60094; not in the log) puts all 40 in one class on each rejected seed: same-pool region–region pairs at load 39 against threshold 36. Whether some larger $P$ accepts at least 9 of 10 seeds at $k=16$ was not searched; one seed costs about four CPU-minutes. Seed-7 pairs at $k=8$ (P6λ) are not touched here.

P6μ2 classifies all 160 failing pairs as shared helper distances between two pools (SEED7 type), and with P6λ's inward helper-offset rule all ten seeds are accepted at unchanged $M$. [HELOFF](DENSITY4_NOH6_HELOFF.md)
