# How many record indices do the greedy rulers force?

In each pool of [ALPHA](DENSITY4_ALPHA.md), ten increasing nonnegative indices place the records. An admissible choice makes all 190 positive differences between the 20 marked endpoints distinct within each pool, with disjoint difference sets across pools. Write $\alpha^*=\max_j\max A_j$. On the first 32,768 greedy rulers, foreign wheel-edge lengths force $\alpha^*\ge823$ under WR and $\alpha^*\ge509$ under STEPS in the specified record order. For arbitrary disjoint-difference rulers, a single nested sequence for each rule forces linear growth.

## Lower bounds from the first pool [proved on paper]

Use the six marks $D=(0,1,3,7,12,20)$ of the first greedy pool, and its ten wheel-edge lengths $d_0,\ldots,d_9$ in WR order. Let $R$ be this pool's record stride and let $E_k$ be the union of the wheel-edge length sets of the remaining $k-1$ pools. At $h=3$, the largest helper offset before scaling is 34. The WR step 21 gives $R=2897$ and the STEPS step 37 gives $R=5073$. These strides are independent of $k$. [WR layout](density4_wr.py), [STEPS layout](density4_steps.py)

For $e<f$, put $n=a_f-a_e$. The two endpoints of record $e$ are $Ra_e+c$ and $Ra_e+c+d_e$. Subtracting the two endpoints in record $e$ from those in record $f$ gives four positive differences
$$
 Rn,\quad Rn+d_f,\quad Rn-d_e,\quad Rn+d_f-d_e.
$$
Positivity follows from $R>2\max d_e$. Every member of $E_k$ is realized inside one foreign record for **all** choices of its index. Equality with any of the four differences would therefore repeat a target difference. Write $N_{ef}(b)$ for the least integer $n\ge b$ for which all four values avoid $E_k$. It exists because $E_k$ is finite. In particular, $a_f-a_e\ge N_{ef}(b)$ whenever $a_f-a_e\ge b$.

Take the nine adjacent pairs. Sort their lower bounds $N_{e,e+1}(1)$ to get $b_1\le\cdots\le b_9$. Put $z_0=0$ and $z_i=\max(b_i,z_{i-1}+1)$. Then
$$
 \alpha^*\ge a_9-a_0\ge \sum_{i=1}^9 z_i.
$$
Indeed, the nine actual adjacent gaps are distinct, since equal gaps would repeat a lower-endpoint difference. Their $i$-th smallest value is at least $b_i$, by sorting the individual lower bounds, and exceeds the previous value by at least one. Summing proves the claim. This calculation uses the record order of the specified layout. The single offset zero works with every order.

### The fixed greedy sequence [exact computation]

The checker forms the actual foreign short differences. To compute longer prefixes, it evaluates the same greedy as WR using an integer bit set. Within a ruler, rejected marks stay rejected when marks or forbidden differences are added. Thus each newly accepted mark exceeds the previous one. For such a candidate $x$, its new differences $x-a$ are positive and distinct. It fails precisely when $x$ belongs to some translate $a+G$, with $G$ the set of used differences from earlier or current marks. The union of these translates, together with $[0,\max a]$, is the bit mask in the checker. The least zero bit gives the identical next mark by induction. The first 128 rulers are also compared directly with WR's implementation. [Greedy rule](density4_rulers.py), [checker](density4_alpha_k.py)

| Greedy pools | WR lower bound on $\alpha^*$ | STEPS lower bound on $\alpha^*$ |
|---:|---:|---:|
| 1 | 45 | 45 |
| 64 | 45 | 45 |
| 128 | 45 | 45 |
| 512 | 81 | 45 |
| 1,024 | 90 | 72 |
| 2,048 | 99 | 72 |
| 4,096 | 155 | 108 |
| 8,192 | 261 | 171 |
| 16,384 | 473 | 285 |
| 32,768 | 823 | 509 |

At 32,768 pools the WR adjacent lower bounds, in record order, are $(100,100,99,100,45,99,99,64,100)$. Sorting and enforcing distinctness gives $(45,64,99,100,101,102,103,104,105)$, whose sum is 823. Every lower bound in the table also holds for larger prefixes, since adding foreign lengths only removes choices. For $k=1$, ALPHA's deterministic algorithm gives the explicit indices $0,1,3,7,12,20,30,44,65,80$ when there are no forbidden gaps. The table therefore shows that increasing $k$ can force a larger index even when the indices are chosen optimally. **[open]** Whether the optimal $\alpha^*$ is unbounded along this one infinite greedy sequence remains open.

Even if the first pool can permute its ten edge lengths, the 32,768-ruler prefix gives $\alpha^*\ge416$ for WR and $\alpha^*\ge414$ for STEPS. For each ordered pair of distinct lengths compute $c_{ef}=N_{ef}(1)$ using the same four offsets. If an order ends in $e,f$, its last gap is at least $c_{ef}$. The minimum cost over all orders of a subset $S$ ending in $f$ is therefore computed by $D(\{f\},f)=0$ and $D(S,f)=\min_{e\in S\setminus\{f\}}(D(S\setminus\{f\},e)+c_{ef})$ for $|S|>1$. Minimizing over the final record for the full set gives a lower bound on span for every order. Only the fixed set of ten wheel-edge lengths of each foreign pool enters $E_k$.

**A finite cutoff for the first pool [proved on paper].** Fix a nonnegative integer $C$ and a candidate first index set with maximum at most $C$ and 45 distinct positive gaps. To decide whether it can be extended to every finite greedy prefix, allowing the other indices to grow, it suffices to check its between-record differences against the foreign wheel-edge lengths in the first $N=RC+20$ rulers. In fact the first $m$ greedy rulers use every integer from 1 through $m$ as a ruler difference. Induct on $m$. If $m$ is still missing, it is the least unused positive integer, so the next ruler starts with $0,m$. Once a difference is used in any of the 15 positions, no later ruler can reuse it. One may stop sooner if the least unused positive difference already exceeds $N$. All first-pool differences are at most $N$, so later rulers add no new obstruction of this kind. A detected collision precludes extension. Conversely, for any chosen finite prefix with no such collision, reserve all its wheel-edge lengths and the first pool's 180 between-record differences, then run ALPHA's finite forbidden-gap construction starting at the second pool. This extends the candidate for that prefix. The cutoff concerns the first pool only.

### Arbitrary disjoint-difference rulers [proved on paper]

For each of WR and STEPS separately, there is a single infinite sequence of six-mark rulers such that, on every prefix of $k\ge2$ pools, the maximum ruler span is $O(k)$ and every valid layout satisfies
$$
 \alpha^*\ge 9k+36.
$$
Keep the same first pool with stride $R$. Its differences are at most $20<R$. For each $n\ge1$, start the next ruler with $0,Rn$ and append four successively larger marks. Maintain the invariant that the only positive multiple of $R$ realized in this ruler is $Rn$. The prescribed gap is unused, since the only multiples taken by earlier rulers are $R,\ldots,(n-1)R$.

Write $k=n+1$ while extending this ruler. For an appended $x$ and each current mark $a$, forbid $x-a$ from the set of already used differences (including the current ruler), and forbid $x\equiv a\pmod R$. The former excludes at most $5\cdot15k=75k$ candidates. The latter excludes at most five residue classes. Among the next $L=150k+12$ integers above the last mark, those classes cover at most $5\lceil L/R\rceil\le L/2+5$, since $R\ge10$. Thus at least $L/2-5=75k+1$ candidates avoid all forbidden residues. One also avoids the finite exclusions. Choose the least such $x$. The new differences are distinct because $x$ exceeds every existing mark. This constructs the sequence inductively, with maximum span on its first $k\ge2$ rulers at most $R(k-1)+600k+48$.

The two smallest marks in each foreign ruler form the wheel edge $(0,1)$, so $\{R,2R,\ldots,(k-1)R\}\subseteq E_k$. Every adjacent gap in the first index set is at least $k$, even if the ten lengths are permuted. Its nine adjacent gaps are distinct, so their sum is at least $k+(k+1)+\cdots+(k+8)=9k+36$. ALPHA supplies admissible indices for these same families and gives $\alpha^*\le693+3420(k-1)$. Thus the worst-case optimal growth over disjoint-difference ruler inputs is linear for either step rule, already among linearly bounded ruler spans. The checker builds examples for $k=2,8,32$. [ALPHA upper bound](DENSITY4_ALPHA.md)

## Original draws [exact computation]

On HOSTM's greedy six-mark rulers we used the original WR and STEPS region draws at $L=6$, ordinary thresholds, $h=3$, $P=9216$. WR uses its seeded greedy stream. STEPS uses HOSTM's redraw tag for seed 1 and ALPHA's seed suffix for seeds 2–5. The first WR-only measurement at $k=64$, seed 1, took 1:41.42 wall and 17,992 KiB peak RSS. Its maximum was 103 in pools 37 and 45. The complete two-rule run for that seed took 6:47.24 and 27,240 KiB on a loaded four-CPU host.

| Pools | Seed | WR max (pools) | WR max/$k$ | STEPS max (pools) | STEPS max/$k$ |
|---:|---:|---|---:|---|---:|
| 32 | 1 | 100 (12) | 25/8 | 103 (3, 6, 14) | 103/32 |
| 32 | 2 | 102 (14, 15, 18) | 51/16 | 103 (7) | 103/32 |
| 32 | 3 | 95 (4, 13, 14, 15) | 95/32 | 108 (7) | 27/8 |
| 32 | 4 | 103 (23) | 103/32 | 102 (23) | 51/16 |
| 32 | 5 | 103 (5) | 103/32 | 103 (18) | 103/32 |
| 48 | 1 | 103 (9, 43) | 103/48 | 101 (11) | 101/48 |
| 48 | 2 | 103 (15) | 103/48 | 102 (8, 33) | 17/8 |
| 48 | 3 | 103 (14) | 103/48 | 95 (6, 11, 16, 20, 27, 41, 45, 46) | 95/48 |
| 48 | 4 | 100 (20) | 25/12 | 103 (46) | 103/48 |
| 48 | 5 | 103 (24) | 103/48 | 103 (13) | 103/48 |
| 64 | 1 | 103 (37, 45) | 103/64 | 103 (58) | 103/64 |
| 64 | 2 | 103 (9, 24, 42) | 103/64 | 100 (53) | 25/16 |
| 64 | 3 | 103 (30, 60) | 103/64 | 103 (3, 49) | 103/64 |
| 64 | 4 | 103 (27) | 103/64 | 103 (7, 32, 44) | 103/64 |
| 64 | 5 | 103 (55) | 103/64 | 101 (24) | 101/64 |
| 128 | 1 | blocked at pool 66, length 2892 | — | 103 (14, 60, 64, 78) | 103/128 |
| 128 | 2 | 108 (107) | 27/32 | 102 (7, 10, 34, 98) | 51/64 |
| 128 | 3 | blocked at pool 83, length 2914 | — | 103 (43, 44) | 103/128 |
| 128 | 4 | 103 (100) | 103/128 | 103 (108) | 103/128 |
| 128 | 5 | 103 (56) | 103/128 | 103 (25, 30) | 103/128 |

Across the 38 completed layouts the maximum index ranges from 95 to 108. All five WR draws at 64 pools give 103. Pool numbers are zero-based and ties are listed. The logged fractions are exact. Each pool count and seed has a separate process and checkpoint. Before an unchanged draw the driver checks for a fixed within-record length already used by another pool. Such a collision would make every draw at that pool fail, at every sampling-window size. The five-seed observations describe only those streams. [Survey and replay log](density4_alpha_k.log), [earlier survey](DENSITY4_ALPHA.md)

**Why two WR draws have no maximum.** At 128 pools, seed 1 puts local marked sites 249,869 and 252,761 in pool 0, a difference of 2,892. Edge 5 of pool 66 has that length. Seed 3 puts sites 238,268 and 241,182 in pool 0, a difference of 2,914, the length of edge 4 of pool 83. Both are collisions for every choice of the later indices. For these 128 rulers the maximum wheel-edge length is 5,559, whereas every WR pool after pool 0 has $R_j-S_j\ge10{,}138$. No between-record difference from those pools can be a foreign wheel-edge length. The checker reconstructs both certificates from the first seeded draw and the fixed rulers. Pool and edge numbers start at zero.

## Load tests at the original row's P [exact computation]

These are the three $L=6$ ordinary rows at layout seed 1, $h=3$, $T=36$, $V=216$. We use RANDOM's original $P=4608$ at $k=2$ and $P=9216$ at $k=4,8$. The ratio is $t/(MV)^{1/3}$, where $M$ is the largest occupied site and $t$ counts certified wheels. The **logged** family retains RANDOM's drawn rulers and wheel positions. The **greedy** family uses HOSTM's greedy rulers and position stream at the same $P$. Within each pair of tests the labels, wheel positions, helper steps and stride are fixed. Replacing the drawn indices can change the WR wheel offset, pool widths and hence the occupied endpoint $M$.

The checker collects the actual index sets produced inside ALPHA's deterministic constructor. It moves each eight-site record by its index displacement times its stride and recomputes the WR wheel offset and reserved width. RANDOM_WR's adapter recovers the marks, helpers and wheel rows and checks their union against the raw sites. RANDOM's host builder checks the global Sidon target, and STEPS's independent occupied-endpoint calculation checks $M$. [ALPHA](density4_alpha.py), [RANDOM_WR](density4_random_wr.py)

| $k$ | Family | Step | Drawn / deterministic $\alpha^*$ | Drawn $M$ | Deterministic $M$ | Drawn ratio | Deterministic ratio | Verdict, max load / $T$ (both) |
|---:|---|---|---:|---:|---:|---:|---:|---|
| 2 | logged | WR | 85 / 80 | 18,625,473 | 18,959,389 | 0.041497657 | 0.041252592 | pass, 36/36 |
| 2 | logged | STEPS | 93 / 88 | 21,890,999 | 21,354,221 | 0.039322171 | 0.039648927 | pass, 36/36 |
| 2 | greedy | WR | 95 / 80 | 26,798,512 | 25,450,660 | 0.036758332 | 0.037396102 | pass, 36/36 |
| 2 | greedy | STEPS | 95 / 80 | 28,092,552 | 26,654,940 | 0.036185031 | 0.036824211 | pass, 36/36 |
| 4 | logged | WR | 87 / 83 | 667,228,418 | 659,687,270 | 0.025176644 | 0.025272215 | pass, 36/36 |
| 4 | logged | STEPS | 95 / 88 | 671,838,860 | 668,049,518 | 0.025118921 | 0.025166325 | pass, 36/36 |
| 4 | greedy | WR | 95 / 88 | 516,550,342 | 493,698,646 | 0.027419012 | 0.027835693 | pass, 36/36 |
| 4 | greedy | STEPS | 93 / 80 | 507,383,209 | 495,882,289 | 0.027583158 | 0.027794774 | pass, 36/36 |
| 8 | logged | WR | 94 / 99 | 4,944,845,678 | 5,013,298,293 | 0.025826671 | 0.025708584 | pass, 36/36 |
| 8 | logged | STEPS | 96 / 98 | 4,925,490,672 | 5,008,154,418 | 0.025860456 | 0.025717383 | pass, 36/36 |
| 8 | greedy | WR | 102 / 151 | 5,045,758,469 | 4,989,411,585 | 0.025458993 (lex) | 0.025554473 (lex) | reject, 38/36 |
| 8 | greedy | STEPS | 107 / 107 | 5,322,447,585 | 5,322,447,585 | 0.025009955 (lex) | 0.025009955 (lex) | reject, 37/36 |

RANDOM with its original position-dependent wheel offset gives the following comparison.

| $k$ | $P$ | $t$ | $M$ | Ratio |
|---:|---:|---:|---:|---:|
| 2 | 4,608 | 66 | 18,574,243 | 0.041535774 |
| 4 | 9,216 | 132 | 657,487,718 | 0.025300366 |
| 8 | 9,216 | 264 | 4,899,354,323 | 0.025906360 |

All six deterministic replacements of the logged layouts pass. They certify $t=66,132,264$ wheels for $k=2,4,8$, respectively. On the logged two-pool WR row the maximum index falls from 85 to 80, while $M$ rises from 18,625,473 to 18,959,389.

The greedy family passes at $k=2,4$. At $k=8$ WR has five marks of incorrect load (maximum 38) and STEPS has four (maximum 37), both before and after the index change. In each of the four rejected layouts a diagnostic lex run still certifies 262 of the 264 individual wheels. Entries marked “lex” use 262 in the numerator and describe that one run. The all-order test requires the initial loads to pass.

The largest nonmark load was 35 on all 27 tested hosts. RANDOM's unchanged initial test checks every mark against $T$ and every other pair against the strict upper threshold. The unchanged lex test checks the marks queried, rule number, wheel certificates and final load. Passing rows also run the full unchanged seven-order replay, with only its search replaced by the already tested host. The replay checks components, edge origins, terminal counts and agreement across orders. [RANDOM](density4_random.py), [complete output](density4_alpha_k.log)

## Reproduction

Run from this directory with assertions enabled. Each survey command is a checkpoint and can be rerun independently.

```sh
set -e
for k in 32 48 64 128; do
    for seed in 1 2 3 4 5; do
        python3 -IB density4_alpha_k.py survey "$k" "$seed"
    done
done > /tmp/alpha-k.full
python3 -IB density4_alpha_k.py bounds >> /tmp/alpha-k.full
for k in 2 4 8; do
    python3 -IB density4_alpha_k.py loads "$k"
done >> /tmp/alpha-k.full
cmp density4_alpha_k.log /tmp/alpha-k.full
```

The short reviewer replay uses the $k=2$ section.

```sh
awk '/^RANDOM original k=/{show=($3=="k=2")} show' density4_alpha_k.log > /tmp/alpha-k2.expected
python3 -IB density4_alpha_k.py loads 2 > /tmp/alpha-k2.actual
cmp /tmp/alpha-k2.expected /tmp/alpha-k2.actual
```

The 20 two-rule survey jobs took 2:21.33–8:45.02 each, with a peak of 28,884 KiB. These overlapping jobs used 1:44:33.29 in summed wall time. The bounds and obstruction certificates took 2:05.53 and 63,968 KiB. The load tests took 0:52.79, 5:10.95 and 6:31.01, peaking at 81,852, 215,120 and 126,016 KiB respectively for 2, 4 and 8 pools. An independent run of the two-pool command reproduced all 126 lines byte for byte in 1:00.53 at 82,124 KiB.

## Literature scope

The estimates here concern record indices in the terminal construction. For Erdős #530 itself, Phal and Gemini give a strict upper coefficient below 1. Bailleul and Riblet prove the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied offline sources, which also include Park's proof. The literature check was limited to these copies. [Phal and Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul and Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar](https://github.com/xinjiegit/sidon-palomar), [Park](https://doi.org/10.5281/zenodo.24528338)
