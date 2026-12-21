# DENSITY4_WRIN: within-pool load of wheel–region pairs (Erdős #530, BOUND part P6o)

This note handles the last class of [DENSITY4_PROOF](DENSITY4_PROOF.md) Part 3(b): pairs $\pi=\{r,x\}$ of one record-region site $r$ and one wheel site $x$ **of the same pool**. Same-position wheel pairs are P6m (t-d62fb907ee, DENSITY4_SIDON.md), two-position wheel pairs are P6n ([DENSITY4_TWOPOS](DENSITY4_TWOPOS.md)), and the cross-pool terms are [DENSITY4_WR](DENSITY4_WR.md). It does **not** close P6 and does not prove $P=O(T)$.

- **[proved on paper]** Proposition 1: the within-pool load of a wheel–region pair is $F+Y$, where $F\in\{0,1\}$ is fixed by the design (it is 1 exactly when $r$ is a record-mark endpoint and the wheel label is an endpoint of the label pair of that mark's length) and $Y=\sum_q c_q[q\in\mathrm{pos}]$ is a weighted count of positions with weights $c_q\le12$ and total weight $\le2(n_R-1)$. Only one shape occurs, and $\omega$ cancels.
- **[proved on paper]** Lemma 2 (tail, DENSITY4_WR Lemma A3 with weight bound $12$) and Theorem 3 (union bound). The bound is $k$-free up to a $\ln k$ in the exponent. For $T\ge1718$ (with $h=3$, $k\le2^{40}$) **every $P\ge w$** satisfies it with room $\theta=T/2$; at the table's $L\le10$ it needs $P/T$ from 17 to $8.5\cdot10^4$ (table below).
- **[exact computation]** Proposition 1 on all 261,120 wheel–region pairs of 7 hosts, **0 mismatches**; Lemma 2 on 279,964 exact tail checks, **0 failures**.

Notation is DENSITY4_PROOF's and `make_pool`'s. Pool $j$ (index dropped) has ruler $D=\{0=d_0<\dots<d_5=S\}$, slot $\sigma=2S+1$, $w=T-h$ positions $\mathrm{pos}\subseteq\{0..P-1\}$, wheel sites $\omega+\sigma p+d$ ($p\in\mathrm{pos}$, $d\in D$), and $n_R=20(h+1)$ region sites $\mathrm{Reg}\subseteq[0,\rho]$. `make_pool` sets $\omega=\max(W,\rho)+\rho+1$ with $W=\sigma\max\mathrm{pos}+S$ the largest wheel offset, so $\omega\ge2\rho+1$ and $\omega\ge W+\rho+1$ (both also hold for DENSITY4_WR's $\overline W$ layout). The pool shift $1+Ra_j$ changes no difference inside a pool.

## 1. The exact load (Proposition 1)

**Lemma 0 (balance) [proved on paper].** In a within-pool additive four-set $a+b=c+e$ (four distinct sites, as `additive_quads` produces), the two sides contain the same number of wheel sites.

*Proof.* Let the left side have more wheel sites. If it has 1 and the right 0: left $\ge\omega>2\rho\ge$ right, using $\omega\ge2\rho+1$. If it has 2 and the right at most 1: left $\ge2\omega$ and right $\le\omega+W+\rho<2\omega$, using $\omega\ge W+\rho+1$. Both contradict $a+b=c+e$. $\square$

(The same argument is in DENSITY4_WR §1, "Within-pool four-sets are unchanged up to translation".)

**Proposition 1 [proved on paper].** Let $\pi=\{r,x\}$ with $r\in\mathrm{Reg}$ and $x=\omega+\sigma p+d$, $p\in\mathrm{pos}$, $d\in D$. For $g\ge1$ write $g=\sigma\Delta_g+e_g$ with $|e_g|\le S$ (unique, since $\sigma=2S+1$). Then the number of within-pool four-sets containing $\pi$ is
$$\mathrm{load_{in}}(\pi)=F+Y,\qquad F=\#\{(r',s):r'\in\mathrm{Reg}\setminus\{r\},\ s=\pm1,\ \Delta_g=0,\ d+sg\in D\},$$
$$Y=\sum_{0\le q<P,\ q\ne p}c_q\,[q\in\mathrm{pos}],\qquad c_q=\#\{(r',s):r'\in\mathrm{Reg}\setminus\{r\},\ s=\pm1,\ \Delta_g\ge1,\ q=p+s\Delta_g,\ d+s\,e_g\in D\},$$
with $g=|r'-r|$ throughout ($c_q$ is defined for every integer $q$, but $q\in\mathrm{pos}$ forces $0\le q<P$, so only those $q$ enter $Y$). $F$ and the $c_q$ depend only on $(D,\mathrm{Reg},r,d,p)$, not on $\omega$ or on the rest of $\mathrm{pos}$.

*Proof.* By Lemma 0 a four-set through $\pi$ has one wheel site and one region site on each side. So it is $\{r,r',x,x'\}$ with $r'\in\mathrm{Reg}\setminus\{r\}$, $x'$ a wheel site $\ne x$, and either $r+x=r'+x'$ (π is a sum pair) or $r+x'=r'+x$ (π is a cross pair). Both say $|x'-x|=|r'-r|=:g$, and for a given $(r',x')$ exactly one of them holds (both would give $r=r'$). Conversely every such $(r',x')$ gives one four-set, and the four-set determines $(r',x')$. So the load is $\#\{(r',x'):|x'-x|=|r'-r|\}=\sum_{r'\ne r}\sum_{s=\pm1}[x+sg\text{ is a wheel site}]$. By the argument of DENSITY4_PROOF Lemma 3, $x+sg=\omega+\sigma(p+s\Delta_g)+(d+se_g)$ is a wheel site iff $p+s\Delta_g\in\mathrm{pos}$ and $d+se_g\in D$ (and then it is one site). If $\Delta_g=0$ the position condition is $p\in\mathrm{pos}$, which holds: that is $F$. Otherwise it is $[q\in\mathrm{pos}]$ with $q=p+s\Delta_g\ne p$: that is $Y$. $\square$

**Lemma 1 (the coefficients) [proved on paper].**

1. $F\in\{0,1\}$, and $F=1$ iff $r$ is an endpoint of a record mark of length $\ell$ and $d$ is an endpoint of the unique label pair $\{d_a<d_b\}$ with $d_b-d_a=\ell$.
2. $c_q\le12$ for every $q$, and $F+\sum_qc_q\le2(n_R-1)$.

*Proof.* (1) $F$ needs a region difference $g\le S$. Record $e$ is $\mathrm{Rr}A_e+c+\tau_e$ with $\tau_e=\{-s_hB_i\}\cup\{\ell_e+s_hB_i\}$, helper step $s_h=S+1$, $\tau_e\subseteq[-s_hB_h,S+s_hB_h]$, a range of width $\mathrm{bw}$, and $\mathrm{Rr}=2\mathrm{bw}+1$ (DENSITY4_WR §3). Two sites of different records differ by at least $\mathrm{Rr}-\mathrm{bw}>S$. In one record, two sites on the same side differ by $s_h|B_i-B_{i'}|\ge S+1$, and sites on opposite sides by $\ell_e+s_h(B_i+B_{i'})$, which is $\le S$ only for $i=i'=0$: the mark pair, at $g=\ell_e$. So only $r'=$ the other mark endpoint can count, and then $F=\#\{s:d+s\ell\in D\}$. By Sidon-with-doubles $\ell$ is the difference of exactly one label pair, so $d+\ell\in D$ iff $d=d_a$, $d-\ell\in D$ iff $d=d_b$, and not both. (2) $q$ fixes $s$ and $\Delta=|q-p|$. Each $d'\in D$ fixes $g=\sigma\Delta+s(d'-d)$, and $g$ allows $r'\in\{r+g,r-g\}$: at most $6\cdot2$. Each $(r',s)$ counts at most once in $F+\sum_qc_q$. $\square$

**[exact computation]** On every checked host the largest $c_q$ is **2**, not 12. Whether $c_q\le2$ holds in general is **[open]** (it would need the region's difference structure in windows of width $\sigma$).

**Update (P6α):** $c_q\le2$ is now proved for every pool `make_pool` builds (every $h\ge0$), and this table is recomputed with $c=2$: see [DENSITY4_CQ](DENSITY4_CQ.md).

## 2. Tail and union bound

**Model.** $\mathrm{pos}$ is a uniform $w$-subset of $\{0..P-1\}$ (as `rng.sample` draws it), independent of $D$ and $\mathrm{Reg}$. In the seeded script the region is drawn after the positions from the same stream, so this independence is a modelling assumption, as in DENSITY4_PROOF Lemma 5. $\omega$ plays no role (Proposition 1), so the $\omega$–$\max\mathrm{pos}$ dependence that DENSITY4_WR had to remove does not arise here. Conditional on $p\in\mathrm{pos}$, $\mathrm{pos}\setminus\{p\}$ is a uniform $(w-1)$-subset of the other $P-1$ points.

**Lemma 2 (tail) [proved on paper].** Conditional on $p\in\mathrm{pos}$, let $\mu=\mathbb E[Y]=\frac{w-1}{P-1}\sum_{0\le q<P,\,q\ne p}c_q$ (only in-range $q$: an out-of-range $q$ is never in $\mathrm{pos}$, and $c_p=0$) and $c\ge\max_qc_q$ (so $c=12$ always works). For every real $t\ge\mu$,
$$\Pr[Y\ge t]\le e^{-\mu/c}\Bigl(\frac{e\mu}t\Bigr)^{t/c}\le\Bigl(\frac{e\bar\mu}t\Bigr)^{t/c},\qquad\bar\mu=\frac{2(n_R-1)(w-1)}{P-1}.$$

*Proof.* This is DENSITY4_WR Lemma A3 with the weight bound $6$ replaced by $c$ and the $w$-subset of $P$ points replaced by the $(w-1)$-subset of $P-1$ points: the indicators are negatively associated (Joag-Dev–Proschan 1983, Thm 2.11), $Y$ is a nonnegative weighted sum of single indicators, and convexity gives $e^{\lambda c_q}-1\le\frac{c_q}c(e^{c\lambda}-1)$. The second inequality uses $\mu\le\frac{w-1}{P-1}\sum_qc_q\le\bar\mu$ (Lemma 1(2); dropping out-of-range $q$ only lowers $\mu$) and monotonicity in $\mu\le t$, as there. $\square$

**Theorem 3 (union bound) [proved on paper, under the model].** Fix $\theta>0$. The expected number of wheel–region pairs (over all $k$ pools) with $Y\ge\theta$ is at most $\frac12$ as soon as
$$P-1\ \ge\ \min\Bigl\{\ \frac{12kwn_R\cdot2(n_R-1)(w-1)}{\theta},\ \ \frac{2e(n_R-1)(w-1)}{\theta}\,(12kwn_R)^{12/\theta}\Bigr\}.$$

*Proof.* Pool $j$ has $P\cdot6\cdot n_R$ potential pairs $(p,d,r)$, each present with probability $w/P$; so the expected count is at most $6kwn_R\max\Pr[Y\ge\theta\mid p\in\mathrm{pos}]$. Each probability is $\le\bar\mu/\theta$ (Markov) and $\le(e\bar\mu/\theta)^{\theta/12}$ (Lemma 2); so each probability is at most the smaller of the two bounds. The stated $P$ is at least the minimum of the two thresholds, so at least one of the two bounds (the one attaining the minimum) is $\le\frac1{12kwn_R}$, and the expected count is $\le6kwn_R\cdot\frac1{12kwn_R}=\frac12$. $\square$

**Corollary 4 (large $T$) [proved on paper].** If $P\ge w$ (which the layout needs anyway) then $\bar\mu\le2(n_R-1)$. So if $\theta\ge4e(n_R-1)$ and $\theta\ge12\log_2(24kwn_R)$, then $e\bar\mu/\theta\le\frac12$, the Chernoff term is $\le2^{-\theta/12}\le\frac1{24kwn_R}$, and Theorem 3 holds for **every** $P\ge w$. With $\theta=T/2$, $h=3$, $n_R=80$: $T\ge8e\cdot79\approx1718$ suffices as long as $24\log_2(24kTn_R)\le T$, e.g. for all $k\le2^{40}$ at $T\ge1718$. So for large $T$ this class never forces $P$ above $w$, and $k$ enters only through $\log k$.

Since $F\le1$, the class's within-pool load stays $\le T-1-\text{cross}$ when $Y\le T-2-\text{cross}$. The room $\theta$ left for $Y$ depends on the cross-pool load of the same pair, which is DENSITY4_WR's business. The log gives two choices: $\theta=T-2$ (no cross load) and $\theta=T/2$ (half the threshold left for cross terms).

**[exact computation, formula only]** Least $P$ from Theorem 3 ($h=3$, from [density4_wrin.log](density4_wrin.log) Part 3):

| $L$ ($T$) | $k$ | $\theta=T-2$: $P/T$ | $\theta=T/2$: $P/T$ |
|---|---|---|---|
| 6 (36) | 1 / 8 | 435 / 907 | $2.1\cdot10^4$ / $8.5\cdot10^4$ |
| 8 (64) | 1 / 8 | 54 / 81 | 772 / 1684 |
| 10 (100) | 1 / 8 | 17 / 22 | 128 / 212 |
| 16 (256) | 1 / 8 | 3.0 / 3.3 | 10.6 / 12.8 |
| 32 (1024) | 1 / 8 | 1.00 / 1.00 | 1.16 / 1.21 |
| 64 (4096) | 1 / 8 | 1.00 / 1.00 | 1.00 / 1.00 |

($P/T=1.00$ means the bound is below $w$ and $P=w$ is printed.) **Reading it.** At the table's $L\le10$ the bound is loose: the measured within-pool load of this class is at most **5** (Part 1 histograms) against room $\ge34$, while the bound pays for $c=12$ (measured 2) and for the full mass $2(n_R-1)$. With $c=2$ the exponent would be $\theta/2$ instead of $\theta/12$, but $c\le2$ is not proved. Even as it stands the class is far from binding at the logged $P$ (DENSITY4_RANDOM's $P/T=128$–$2048$) once $L\ge10$, and it is $k$-free up to $\log k$, unlike the cross-pool ww term (DENSITY4_TAIL: $P=O(kT)$).

## 3. The checker

[density4_wrin.py](density4_wrin.py) imports `density4_random` and `reach_fastrefine` unchanged.

- **Part 1.** For 7 hosts, $(L,k,P)\in\{(6,1,576),(6,1,4608),(6,2,4608),(6,4,9216),(8,1,2048),(8,2,65536),(10,1,3200)\}$, $h=3$, seed 1, it counts the within-pool four-sets through every wheel–region pair directly from `additive_quads` of each pool's block, and compares with $F+Y$ from Proposition 1. **261,120 pairs, 0 mismatches.** It asserts Lemma 1: $F\le1$, the exact $F=1$ characterisation (e.g. $1320=20\cdot2\cdot33$ pairs at $L=6$, $k=1$), $c_q\le12$, $F+\sum c_q\le2(n_R-1)$. Largest $c_q$: 2. Largest within-pool load: 5 ($L=10$).
- **Part 2.** Lemma 2 against exact laws of $Y$ (a DP over the nonzero weights, the zero-weight points counted by a binomial; means asserted equal to $\mu$ in exact fractions), at every attained integer $t\ge\max(\mu,1)$, with $c=\max_qc_q$ (the sharpest allowed; it implies $c=12$): (a) on all 296 distinct nonempty in-range $(P,w,\{c_q:0\le q<P\})$ met in Part 1 (weights at $q<0$ or $q\ge P$ dropped, since those $q$ are never in $\mathrm{pos}$; pairs with no in-range weight have $Y=0$): 3,522 checks, 0 failures, tightest bound/probability $2.0225$; (b) exhaustively on every multiset of nonzero weights from $\{1,2,3,6,12\}$ on $n=P-1\le10$ points, every $m=w-1$: 7,997 multisets, 276,442 checks, 0 failures. Tightest bound/probability in (b) $1.1052$.
- **Part 3.** The table above.

**Run:** `python3 -IB density4_wrin.py > density4_wrin.log` (assertions on), **31 s wall on one core, peak RSS 72 MB**. Per-host times go to stderr. Two runs gave byte-identical logs (sha256 `b74bd373…`).

## Claims

- [proved on paper] Lemma 0, Proposition 1, Lemma 1, Lemma 2, Theorem 3, Corollary 4, under the uniform-positions model (Lemma 2 onward).
- [exact computation] Proposition 1 and Lemma 1 on 261,120 pairs of 7 hosts; Lemma 2 on 279,964 exact tail checks; the $P$ table (formula evaluated).
- [heuristic] That the class is far from binding at the logged rows (measured load $\le5$; the logged total wheel–region load $\le12$ includes cross terms).
- [open] $c_q\le2$ in general; the joint room with the cross-pool load of the same pair; $P=O(T)$ for the whole layout.
