# The cross-pool term for a same-position wheel pair

## Counterexample at seed 7 [exact computation]

The same-position split fails on a layout produced by the original NOH6 generator. At ordinary level $L=6$, with $k=8$, $h=3$, $P=4608$ and seed 7, the wheel pair below has **initial load 53**. The formula observed on the seven earlier layouts gives 33. The extra 20 four-sets all use region sites in pool 0. [Replay log](density4_noh6_split.log)

| Pair | Pool and location (zero-based) | Sites | Difference |
|---|---|---:|---:|
| Wheel sites $x,y$ | Pool 5, position 249, labels 0 and 300 | 113949655083, 113949655383 | 300 |
| Helper sites $u,v$ | Pool 0, record 0 | 62086, 62386 | 300 |

The initial load counts four-element sets containing $x,y$ that split into two pairs with equal sums. Here all four sites are distinct and $x+v=y+u=113949717469$, so the two helpers give one cross-pool completion. The row has $w=33$, $A_5(249)=0$ and the label pair is a wheel edge. Its within-pool contributions are 32 parallel completions and one pair of record marks. The full load of 53 exceeds the initial-load threshold $T=36$. Of the $8\cdot33\cdot15=3960$ same-position pairs in the host, exactly 33 have positive cross-pool load, one copy of this label pair at each position of pool 5.

**Why 20 [proved on paper from the logged ruler].** Pool 0 has $S_0=29$, so its helper step is 30. For $h=3$ its offsets use $B=(0,11,24,34)$. On each side of each of the ten records, the helpers at indices 2 and 3 are $30(34-24)=300$ apart. This gives two pairs in each record. Since $34-24$ is the only positive difference 10 in $B$, these are the only same-side matches. A difference across sides is a nonzero record length modulo 30. The inter-record gap exceeds 300, since the common upper bound on record width is $29+2\cdot30\cdot34=2069$ and the record starts are spaced by at least twice this bound plus one. Thus pool 0 alone contributes exactly 20. [DENSITY4_WR, §3, Lemma B1](DENSITY4_WR.md)

## The exact load [proved on paper]

Consider the record regions and wheel offsets constructed by `density4_noh6.make_host`. Assume the NOH6 slot and position rule and at least two positions per pool. For a wheel pair $x<y$ in pool $j$ at one position $p$, write $e=y-x$. Let $R_i(e)$ count unordered pairs of region sites in pool $i$ at distance $e$, including both record marks and helpers. Then the initial load of the wheel pair is
$$
(w-1)+2A_j(p)+[e\text{ is a wheel-edge length in }j]+\sum_{i\ne j} R_i(e).
$$
Here $A_j(p)$ counts three-term progressions of positions centred at $p$. The sum depends only on the ruler difference and the other record regions, so a positive term recurs at every position of pool $j$ for that label pair.

**Inside pool $j$.** The wheel-only completions contribute $(w-1)+2A_j(p)$. [DENSITY4_NOH6_MONO, Lemma 1](DENSITY4_NOH6_MONO.md#lemma-1-proved-on-paper)

Subtract the pool's common shift from all four sites. The region lies in $[0,\rho_j]$ and the wheel lies in $[\omega_j,\omega_j+W_j]$, where $W_j=\sigma_j\max(\mathrm{pos}_j)+S_j$ and $\omega_j=\max(W_j,\rho_j)+\rho_j+1$. A wheel–region pair has difference at least $\omega_j-\rho_j>W_j\ge e$, and its sum is at most $\omega_j+W_j+\rho_j<2\omega_j\le x+y$ in these coordinates. Thus it satisfies neither additive relation for the two remaining sites. Two region sites also have sum less than $x+y$. They complete the pair precisely when their absolute difference is $e$. [DENSITY4_WR, §1, separation](DENSITY4_WR.md)

For a single record of length $d$ the sites relative to its left mark are $-sB_a$ and $d+sB_a$, with $s=S_j+1$, $B_0=0$ and the other $B_a$ distinct positive integers. Differences on one side are multiples of $s$. Across sides they are $d+s(B_a+B_b)$. Since $0<e<s$, a match requires $a=b=0$ and $d=e$. Each wheel-edge length occurs in exactly one record, by the Sidon property of the ruler. Distinct records have site separation at least $(2\mathrm{bw}+1)-\mathrm{bw}>S_j$, since each occupies an interval of width $\mathrm{bw}\ge S_j$ and their starts differ by a positive multiple of $2\mathrm{bw}+1$. This proves the within-pool region term. [DENSITY4_WR, §3, Lemma B1](DENSITY4_WR.md)

**Across pools.** Every completion meeting another pool consists of a pair at distance $e$ in a single other pool $i$. Indeed the block spacing exceeds twice the maximum block width, so an equal-sum identity forces equality of the two sums of block indices. Those indices are Sidon with doubles, so the two multisets of indices agree. With $x,y$ in pool $j$, a four-set meeting another pool must therefore have one site of each pool on each side of the identity. Conversely, each such matching difference gives one four-set. [DENSITY3, Block layouts, Lemma 1](DENSITY3.md#block-layouts)

NOH6 excludes wheel–wheel pairs in $i$ at this difference. Also $\max(\mathrm{pos}_i)\ge1$ because there are at least two distinct nonnegative positions. Hence $W_i\ge\sigma_i>S_{\max}\ge e$, and every wheel–region difference in $i$ is at least $\omega_i-\rho_i>W_i$. The remaining cross-pool completions are precisely the $R_i(e)$ region pairs. This proves the formula. [DENSITY4_NOH6, The rule and Theorem 1(b)](DENSITY4_NOH6.md#the-rule)

## Replay [exact computation]

Run from this directory with assertions enabled.

```sh
python3 -IB density4_noh6_split.py > replay.log
cmp replay.log density4_noh6_split.log
```

The checker calls the existing NOH6 host generator and checks its primes, slots and position congruences. It compares the formula above with the four-set index on every same-position pair. For the displayed witness it also checks the actual set of completions directly against the host, using the two possibilities $v-u=y-x$ and $u+v=x+y$ for $u<v$. The measured replay took 27.25 seconds and peaked at 88,116 KiB RSS. [Checker](density4_noh6_split.py)

## Scope [open]

Whether terminal graphs can carry linearly many isolated non-h-perfect atoms (BOUND P6) remains open. The formula above concerns initial loads, before any replay. A [region construction that removes the cross-pool term](DENSITY4_NOH6_REGION.md) gives a uniform same-position load bound under the midpoint rule.

[DENSITY4_NOH6_CROSS](DENSITY4_NOH6_CROSS.md) surveys how often the cross-pool term fires (only at $k=8$ among the seven rows) and gives it in closed form.

## Background [proved on paper in the cited sources]

For Erdős #530, Phal–Gemini give an upper bound with coefficient strictly below one. On the lower-bound side, Bailleul–Riblet give the coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ found in the available sources is the 3 October 2026 sidon-palomar report. Park gives a later proof of that coefficient. [Phal–Gemini, main theorem](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul–Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar, research report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex), [Park](https://doi.org/10.5281/zenodo.24528338)
