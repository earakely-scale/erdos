# How large must the record-region indices be?

**[proved on paper]** For either helper-step rule in HOSTM, one can choose all ten-index sets deterministically with
$$
  \alpha^*=\max_j\max A_j \le f(k)=693+3420(k-1).
$$
This uses the same rulers, strides and record lengths as the original layout. The proof reserves the short differences of *future* pools before placing the first record. [DENSITY4_HOSTM, item 1](DENSITY4_HOSTM.md)

## The choice of indices [proved on paper]

Fix all $k\ge1$ six-mark rulers. Their positive differences are distinct within and across rulers. Pool $j$ uses ten distinct edge lengths $d_e\in[1,S_j]$. Write $R_j=2(S_j+2s_j B_h)+1$ for its record stride. The argument needs only $R_j>2S_j$. Given increasing indices $a_0,\ldots,a_9$, the endpoints of record $e$, up to a common translation, are $R_j a_e$ and $R_j a_e+d_e$.

1. **Reserve differences.** Start with the set $T$ of all $10k$ edge lengths. After each completed pool add its 180 between-record differences to $T$. Before choosing pool $j$, with pools numbered from 1, form
   $$
   F_j=\{n\ge1: |R_j n-t|\le S_j\text{ for some }t\in T\}.
   $$
   Each $t$ contributes at most one integer because $2S_j<R_j$. The current pool's ten edge lengths contribute none because $R_j-S_j>S_j$. Thus $|F_j|\le10(k-1)+180(j-1)\le190(k-1)$.

2. **Choose a ruler avoiding $F_j$.** Starting with the empty set, insert the least nonnegative integer $x$ that keeps all positive gaps distinct and outside $F_j$. Sort the ten indices once all are chosen. With $m\le9$ existing indices there are $\binom m2$ old gaps. The $m$ occupied integers are forbidden. Also exclude $x=a\pm g$ for each old index $a$ and each forbidden or old gap $g$. If two new gaps coincide then $|x-a|=|x-b|$ for distinct old indices, which forbids at most one integer midpoint per pair. The total number excluded is at most
   $$
   m+2m\bigl(|F_j|+\tbinom m2\bigr)+\tbinom m2 \le 693+18|F_j|.
   $$
   Among the integers from zero through this bound at least one remains. Every inserted index therefore satisfies the claimed bound. Distinct positive gaps make the indices Sidon with doubles, since any equality of two different unordered pair sums would give a repeated positive gap.

3. **Check the target.** For records $e<f$, put $n=a_f-a_e$. Their four endpoint differences lie in $[R_j n-S_j,R_j n+S_j]$, with offsets $0,d_f,-d_e,d_f-d_e$. These offsets are distinct because the two lengths are positive and different. Different record pairs have different $n$, hence disjoint intervals. All 180 between-record differences avoid $T$ by the choice of gaps. The ten within-record differences are the reserved $d_e$. Adding the 180 new values preserves this assertion for the next pool. Induction gives 190 distinct positive differences per pool and disjoint difference sets across pools. These are the target conditions tested by `draw_region`.

**Why reserve the future lengths?** For example take the first greedy ruler $D=(0,1,3,7,12,20)$ at $h=3$ under WR. Its stride is $R_1=2897$. With no reserved gaps the first two indices are 0 and 1, so two lower record endpoints have difference 2897. The valid second ruler $2897D$ has a within-record edge of that very length, independently of its own index set. Reserving its short differences forbids gap 1 in the first pool.

**Original sampling rule [proved on paper, independent uniform draws].** Even at $k=1$, the returned maximum has unbounded support in the ideal sampling model. At each of finitely many successive window sizes, all 20,000 trials can draw $\{0,\ldots,9\}$ and fail. In any sufficiently large next window a trial can draw a high translate of $\{2^i-1:0\le i<10\}$. Its positive gaps are distinct because the power of two dividing $2^b-2^a=2^a(2^{b-a}-1)$ determines $a$, then the odd factor determines $b$. Step 3 makes this a successful draw for one pool. Each finite sequence described has positive probability. This distinction concerns the sampling model. The finite Python seed runs are measured below.

## Effect on host size and the ratio [proved on paper]

Let $X=\max(B_h,\max_j S_j)$, $s^*=\max_j s_j$, $C=2X+4s^*B_h+1$, and let $a$ be the last outer pool index $a_{k-1}$ from HOSTM. With $W_0=(2X+1)P$, define $M_0=2(2a+1)W_0+3a+2$, the part of the HOSTM bound independent of the region term. Substitution in Lemma H1 gives
$$
 M\le\mathrm{Mb}(s^*,f(k))=M_0+2(2a+1)C(f(k)+1).
$$
Consequently for this layout and positive $t,V$,
$$
 \frac{t^3}{MV}\ge \frac{t^3}{M_0V}\left(1+
       \frac{C(f(k)+1)}{(2X+1)P}\right)^{-1}.
$$
The factor describes a cost in the **bound**. It gives comparisons at the same $t,V$. For the HOSTM greedy family at $h=3$, $X=\Theta(k)$, $a=O(k^2)$, WR has $s^*\le X+1$, and STEPS has $s^*/(X+1)=O(\log(k+1))$. Thus the size bound is $O(k^3(P+k))$ for WR and $O(k^3(P+k\log(k+1)))$ for STEPS. Relative to the wheel term, the guaranteed ratio loses at most a factor $1+O(k/P)$ or $1+O(k\log(k+1)/P)$, respectively. Taking $P$ at least a fixed multiple of the corresponding numerator keeps that factor bounded. [DENSITY4_HOSTM, H1 and H4–H5](DENSITY4_HOSTM.md), [DENSITY4_PROOF, Lemma 1](DENSITY4_PROOF.md)

**[open]** A deterministic choice with an absolute bound on $\alpha^*$ for this family, the typical size of the original draw for larger $k$, and the load tests for the replacement layouts remain open.

## Seed survey [exact computation]

The survey uses HOSTM's growing-$k$ family, with greedy six-mark rulers, ordinary level 6, $h=3$ and $P=9216$. For each of five seeds and each $k$, it runs WR's unchanged pool builder and the original `draw_region` again at the STEPS prime strides. A `Random` subclass records the size $Z$ of the last ten-index sample in each pool. The WR stream uses the seed argument of `layout_greedy`. STEPS seed 1 uses HOSTM's redraw tag, and seeds 2–5 append the seed number to that tag. The log lists each pool's final $Z$ in order. The checker enumerates all 190 target differences per pool for both draws and for both deterministic replacements. It checks the local counting bound during construction, evaluates HOSTM's $\mathrm{Mb}$, and compares the observed random maxima to $f(k)$ on every row. [Checker](density4_alpha.py), [full log](density4_alpha.log)

Each range runs over the five seeds. The $Z$ columns give the largest final window among the $k$ pools of each run. The deterministic rule depends on the rulers and steps alone, so all five seeds give the same deterministic maximum.

| $k$ | WR $\alpha^*$ | WR max $Z$ | WR deterministic $\alpha^*$ | STEPS $\alpha^*$ | STEPS max $Z$ | STEPS deterministic $\alpha^*$ |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 87–95 | 88–96 | 80 | 93–95 | 96 | 80 |
| 4 | 93–103 | 96–104 | 88 | 93–95 | 96–104 | 80 |
| 8 | 95–102 | 96–104 | 151 | 93–111 | 96–112 | 107 |
| 16 | 95–99 | 96–104 | 151 | 95–103 | 96–104 | 119 |
| 32 | 95–103 | 96–120 | 229 | 102–108 | 104–112 | 186 |

The largest sampled index in all 50 layouts was 111, at $k=8$. The largest sampling window was 120, at $k=32$. Thus increasing $k$ from 8 to 32 enlarged the largest window observed while the largest returned index at $k=32$ was 108. The seed-1 maxima for both rules match the accepted HOSTM log at each of the five $k$ values. [HOSTM log](density4_hostm.log)

From this directory, reproduce and compare the log with

```sh
python3 -IB density4_alpha.py > /tmp/density4_alpha.replay
cmp density4_alpha.log /tmp/density4_alpha.replay
```

The full run took 16 min 24.60 s wall time and 18,956 KiB peak RSS with GNU time. A second full run took 15 min 26.21 s and 19,104 KiB and reproduced all 75 lines byte-for-byte. Log SHA-256 is `d80318a233c86a234c843fe39b2aadadd7b3b77982d623a92c2f9bc3632a6a54`.

**Literature scope.** The host-size estimate concerns the terminal construction within #530. For the extremal problem, Phal and Gemini give the strict upper bound below $\sqrt N$. Bailleul and Riblet give the lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of $2/(3\sqrt3)$ in the supplied references, which also include Park's proof. The literature check was limited to those offline copies. [Phal and Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984), [Bailleul and Riblet](https://arxiv.org/abs/2605.03181), [sidon-palomar](https://github.com/xinjiegit/sidon-palomar), [Park](https://doi.org/10.5281/zenodo.24528338)
