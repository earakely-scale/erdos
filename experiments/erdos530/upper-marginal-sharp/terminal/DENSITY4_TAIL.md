# DENSITY4_TAIL: a tail bound for $N(\Delta)$ and the union-bound $P$ (Erdős #530, BOUND part P6i)

**Updated bound.** The Poisson MGF bound now holds for every positive gap in the uniform fixed-size model. The original two-family estimates below are followed by a stronger result with doubled tail exponents and a recomputed table. [Proof](DENSITY4_POISSON_GEN.md), [24-row table](density4_poisson_gen.log)

This note handles item 3 of "What is missing" in [DENSITY4_PROOF](DENSITY4_PROOF.md). It proves a tail bound for the gap count of a uniform $w$-subset and turns it into a union bound for the cross-pool wheel–wheel load. It does **not** close P6 and does **not** prove $P=O(T)$. Under the worst-case $H$ the bound it gives is $P=O(kT)$ for fixed $k$ as $T\to\infty$, and far larger at the table's small $T$.

**Out of scope, as the task asks:** the $\Delta=0$ event (DENSITY4_PROOF item 4: a pool $j'$ with $\delta\in\mathrm{diff}(D_{j'})$ adds exactly $w$), the wheel–region and region–region terms (item 2) and every within-pool load (Part 3). Theorem 3 bounds only $\sum_{j'\ne j,\ \Delta_{j'}\ge1}\mathrm{ww}_{j'}(\delta)$.

Notation is DENSITY4_PROOF's. $X\subseteq\{0,\dots,P-1\}$ is a uniform $w$-subset, $1\le\Delta\le P-1$, and
$$N(\Delta)=\#\{p:p\in X,\ p+\Delta\in X\},\qquad \mu=\mathbb E N(\Delta)=\frac{(P-\Delta)\,w(w-1)}{P(P-1)}\le\bar\mu:=\frac{w(w-1)}{P}.$$

## Step 1: the tail of $N(\Delta)$

**Lemma 1 (two families of disjoint pairs) [proved on paper].** Let $A$ be the pairs $(p,p+\Delta)$, $0\le p\le P-1-\Delta$, with $\lfloor p/\Delta\rfloor$ even, and $B$ those with $\lfloor p/\Delta\rfloor$ odd. Within each family the pairs are pairwise disjoint.

*Proof.* In family $A$ a site $q$ can only be a left end if $\lfloor q/\Delta\rfloor$ is even, and only a right end if $\lfloor q/\Delta\rfloor=\lfloor(q-\Delta)/\Delta\rfloor+1$ is odd. So no site is both, and each site is the left (right) end of at most one pair. $B$ is the same with parities swapped. $\square$

**Lemma 2 (MGF) [proved on paper].** For every $\lambda\ge0$,
$$\mathbb E\,e^{\lambda N(\Delta)}\le\exp\Bigl(\tfrac{\mu}{2}\bigl(e^{2\lambda}-1\bigr)\Bigr).$$

*Proof.* Let $X_0,\dots,X_{P-1}$ be the indicators of $X$. They are a permutation distribution (a uniform permutation of $(1^w,0^{P-w})$), so they are negatively associated (NA): Joag-Dev and Proschan, *Negative association of random variables with applications*, Ann. Statist. 11 (1983) 286–295, Theorem 2.11. By their property P6, nondecreasing functions of disjoint subsets of NA variables are NA. So by Lemma 1 the products $Y_\pi=X_pX_{p+\Delta}$, $\pi\in A$, are NA, and so are those of $B$. For NA variables and nonnegative nondecreasing $f_\pi$, $\mathbb E\prod f_\pi(Y_\pi)\le\prod\mathbb E f_\pi(Y_\pi)$ (the definition of NA, applied by induction on the number of factors). With $f_\pi=e^{s Y_\pi}$, $s\ge0$, and $q=\frac{w(w-1)}{P(P-1)}=\Pr[Y_\pi=1]$,
$$\mathbb E\,e^{sS_F}\le(1+q(e^s-1))^{|F|}\le\exp(\mu_F(e^s-1)),\qquad S_F=\sum_{\pi\in F}Y_\pi,\ \mu_F=q|F|,\ F\in\{A,B\}.$$
Since $N=S_A+S_B$ and $\mu_A+\mu_B=\mu$, Cauchy–Schwarz gives
$$\mathbb E\,e^{\lambda N}\le\bigl(\mathbb E e^{2\lambda S_A}\,\mathbb E e^{2\lambda S_B}\bigr)^{1/2}\le\exp\Bigl(\tfrac{\mu_A+\mu_B}{2}(e^{2\lambda}-1)\Bigr).\ \square$$

**Theorem 1 (tail) [proved on paper].** For every real $t\ge\mu$,
$$\Pr[N(\Delta)\ge t]\le e^{-\mu/2}\Bigl(\frac{e\mu}{t}\Bigr)^{t/2}\le\Bigl(\frac{e\bar\mu}{t}\Bigr)^{t/2}.$$

*Proof.* Markov's inequality for $e^{\lambda N}$ and Lemma 2 give $\Pr[N\ge t]\le\exp(-\lambda t+\frac\mu2(e^{2\lambda}-1))$. Put $2\lambda=\ln(t/\mu)\ge0$. The second inequality holds because $\mu\mapsto-\mu/2+\frac t2\ln\mu$ is nondecreasing for $\mu\le t$, and $\mu\le\bar\mu$ (if $t<\bar\mu$ the right side is $>1$ anyway). $\square$

So $N(\Delta)$ is dominated, in the Chernoff sense, by twice a Poisson variable of mean $\mu/2$. The loss against a Poisson($\mu$) tail is the exponent $t/2$ instead of $t$.

**[exact computation]** [density4_tail.py](density4_tail.py) computes the exact distribution of $N(\Delta)$ for **every** $2\le P\le60$, $2\le w\le P$, $1\le\Delta\le P-1$ (70,210 points). It splits $\{0..P-1\}$ into the $\Delta$ residue chains mod $\Delta$; on a chain of length $L$, the $k$-subsets with $r$ runs number $\binom{k-1}{r-1}\binom{L-k+1}{r}$ and have $k-r$ adjacent pairs; the chains are convolved exactly in integers. It asserts:

- $\mathbb E N(\Delta)=\mu$ exactly (Fractions) at all 70,210 points;
- Theorem 1's first bound at every integer $t\ge\max(1,\mu)$: 374,594 checks, **0 failures**. At $t=\mu$ the bound is exactly 1. Over $t>\mu$ the smallest ratio bound/probability is $1.0172$, at $(P,w,\Delta,t)=(59,58,29,29)$;
- Lemma 2 at $\lambda\in\{0.05,0.1,0.25,0.5,1,2\}$: 421,260 checks, **0 failures** (compared in logs, since the bound overflows a float at large $\lambda$).

It also reports, without asserting, that the *independent-pairs* bound $\mathbb E e^{\lambda N}\le\exp(\mu(e^\lambda-1))$ (the Poisson($\mu$) MGF) held at all 421,260 points. The follow-up proof establishes this stronger bound in general and doubles the exponents below ($t/2\to t$, $\theta/12\to\theta/6$, $\theta/2\to\theta$). The NA route used here does not give it, because the pairs $(p,p+\Delta)$ and $(p+\Delta,p+2\Delta)$ share a site.

**Run:** `python3 -IB density4_tail.py > density4_tail.log`, 7.9 s wall on one core, peak RSS 12.7 MB. Two runs gave byte-identical logs. Timing and RSS go to stderr, not into the log.

## Step 3: the union-bound $P$

Fix pool $j$ and a wheel pair $\pi$ of it with difference $\delta$. For $j'\ne j$ write $\delta=\sigma_{j'}\Delta_{j'}+e_{j'}$ as in DENSITY4_PROOF Lemma 3, and let
$$L'(\pi)=\sum_{j'\ne j:\ \Delta_{j'}\ge1}m_{j'}(e_{j'})\,N_{j'}(\Delta_{j'}),\qquad H(\pi)=\sum_{j'\ne j:\ \Delta_{j'}\ge1}m_{j'}(e_{j'})=h_1(\pi)+6h_6(\pi),$$
with $h_1$ ($h_6$) the number of pools with $m_{j'}=1$ ($m_{j'}=6$, i.e. $e_{j'}=0$).

**Assumptions (Lemma 5's model).** Each $\mathrm{pos}_{j'}$ is a uniform $w$-subset of $\{0..P-1\}$, and the $\mathrm{pos}_{j'}$ ($j'=1..k$) are mutually independent and independent of the rulers. The rulers $D_{j'}$ are fixed. **$H$ assumption:** $H(\pi)\le H$ for every wheel pair $\pi$ of every pool. The only general value is $H=6(k-1)$ (DENSITY4_PROOF, "Worst case").

**Lemma 3 (one wheel pair) [proved on paper].** Conditional on $\mathrm{pos}_j$, for $\theta>0$,
$$\Pr[L'(\pi)\ge\theta]\le\min\Bigl\{\frac{\bar\mu H(\pi)}{\theta},\ \Bigl(\frac{e\bar\mu H(\pi)}{\theta}\Bigr)^{\theta/12}\Bigr\},$$
and if $h_6(\pi)=0$ the second term improves to $\bigl(e\bar\mu h_1(\pi)/\theta\bigr)^{\theta/2}$.

*Proof.* Given $\mathrm{pos}_j$, $\pi$ and all $(\Delta_{j'},e_{j'})$ are fixed and the $N_{j'}$ are independent. The first term is Markov with $\mathbb E L'\le\bar\mu H(\pi)$ (Lemma 5). For the second, by independence and Lemma 2 at $\lambda m_{j'}$, and since $x\mapsto e^{2\lambda x}-1$ is convex and $0$ at $0$, so that $e^{2\lambda m}-1\le\frac m6(e^{12\lambda}-1)$ for $0\le m\le6$:
$$\mathbb E e^{\lambda L'}\le\exp\Bigl(\sum_{j'}\tfrac{\bar\mu}{2}(e^{2\lambda m_{j'}}-1)\Bigr)\le\exp\Bigl(\tfrac{\bar\mu H(\pi)}{12}(e^{12\lambda}-1)\Bigr).$$
Markov with $12\lambda=\ln(\theta/(\bar\mu H(\pi)))$ gives the bound when $\theta\ge\bar\mu H(\pi)$; otherwise it exceeds 1. With $h_6=0$ use $e^{2\lambda}-1$ directly and $2\lambda=\ln(\theta/(\bar\mu h_1))$. $\square$

**Theorem 3 (union bound) [proved on paper, under the assumptions above].** Each pool has $6w$ wheel sites, so at most $\binom{6w}2\le18w^2$ wheel pairs, and at most $18kw^2$ in all. Hence $\Pr[\exists\pi:\ L'(\pi)\ge\theta]\le\frac12$ as soon as
$$P\ \ge\ \min\Bigl\{\ 36kw^2\cdot\frac{w(w-1)H}{\theta},\ \ \frac{e\,w(w-1)H}{\theta}\,(36kw^2)^{12/\theta}\Bigr\},$$
and, if no wheel pair has a pool with $m_{j'}=6$ and $\Delta_{j'}\ge1$ (so $H=h_1\le k-1$), as soon as $P\ge\frac{e\,w(w-1)(k-1)}{\theta}(36kw^2)^{2/\theta}$.

*Proof.* Lemma 3, averaged over $\mathrm{pos}_j$, summed over the $\le18kw^2$ pairs, each term $\le\frac1{36kw^2}$ under the stated $P$. $\square$

**Reading it.** Take $\theta=T/2$ (half the threshold left for the cross-pool ww term) and $w=T-h$.

- *Large $T$, fixed $k$ [proved on paper].* If $T\ge24\ln(36kw^2)$, then $(36kw^2)^{24/T}\le e$, and the Chernoff term gives $P\ge2e^2w(w-1)H/T$, and since $w(w-1)\le T^2$, $P\ge2e^2\cdot6(k-1)\,T\approx88.7(k-1)T$ suffices in the worst case. That is $P=O(kT)$, **not** $O(T)$: the factor $H$ is DENSITY4_PROOF's item 1, untouched here.
- *Table sizes [exact computation, formula evaluated in the log].* At $T\le100$ the factor $(36kw^2)^{24/T}$ is huge, since $\ln(36kw^2)\approx10$–$17$ is comparable to $T/24$. With $h=3$ and worst-case $H=6(k-1)$, the required $P/T$ is $4.9\cdot10^4$ ($L=6$, $k=2$), $3.2\cdot10^3$ ($L=8$, $k=2$) and $762$ ($L=10$, $k=2$). Markov is better only at $L=4$, where it still needs $P/T\ge8.9\cdot10^4$. DENSITY4_RANDOM's searches accepted $P/T$ of 128–2048 for the *whole* layout. So at these sizes Theorem 3 explains nothing about the measured $P$, and does not claim to.
- *The $m=6$ pools cost the most.* With $h_6=0$ the required $P/T$ drops to $15.5$ ($L=6$, $k=2$), $8.7$ ($L=10$, $k=2$), $64$ ($L=10$, $k=8$). An $m=6$ pool needs $\delta\equiv0\pmod{\sigma_{j'}}$ with $\Delta_{j'}\ge1$. **[open]** Whether the layout can avoid it for every wheel pair, e.g. by DENSITY4_PROOF's slot condition (no $\delta\le\sigma_jP$ a common multiple of many slots). Between the two cases, the general MGF $\exp(-\lambda\theta+\frac{\bar\mu}2[h_1(e^{2\lambda}-1)+h_6(e^{12\lambda}-1)])$ can be optimised numerically per $(h_1,h_6)$; this is not done here.

**The average $H$ does not plug in.** A union bound needs every pair: summing Lemma 3 gives $\sum_\pi(e\bar\mu H(\pi)/\theta)^{\theta/12}$, a moment of order $\theta/12$ of $H(\pi)$, not its mean. DENSITY4_PROOF's average $\overline H\le\frac65(1+\ln k)$ is over $\delta$ in a full period, not over the wheel-pair differences that occur. **[open]** The distribution of $H(\pi)$ over actual wheel pairs; with it, Theorem 3's sum form gives the "average" $P$.

**Where a single-class threshold is tiny.** DENSITY4_RANDOM measured the same-position wheel pairs at total initial load exactly $T-1$. For such a class the room left for $L'$ is $\theta=1$, and Theorem 3 then needs $P\ge36kw^2\cdot w(w-1)H$ (Markov), i.e. $P=\Theta(kw^4H)$. **[heuristic]** For those pairs the cross-pool ww term is better handled exactly (DENSITY4_PROOF Part 3: their difference lies in $\mathrm{diff}(D_j)$, so $|\delta|\le S_j$, and $\Delta_{j'}\ge1$ needs $S_j>S_{j'}$) than by a tail bound.

## Claims

- [proved on paper] Lemmas 1–3, Theorems 1 and 3, under Lemma 5's independence model (a modelling assumption about the seeded script, as in DENSITY4_PROOF).
- [exact computation] Theorem 1 and Lemma 2 at every point of the $P\le60$ grid; the required-$P$ table in [density4_tail.log](density4_tail.log).
- [heuristic] The remark on same-position pairs.
- [open] A $k$-free $H$ or the distribution of $H(\pi)$; avoiding $m=6$ pools; $\Delta=0$, wr, rr and within-pool loads; $P=O(T)$.

[DENSITY4_HDIST](DENSITY4_HDIST.md) computes the distribution of $H(\pi)$ over every wheel pair of DENSITY4_RANDOM's $k\ge2$ layouts (max $H$ 6, 13, 15 at $k=2,4,8$, below $6(k-1)$ for $k\ge4$; $h_6\ge1$ on 1.3–3.7% of pairs) and a [heuristic] realised-layout estimate of Theorem 3's sum form with the optimised MGF, which needs $P/T$ of 279–13,880 against the worst case's 762–858,800, almost all of it from the $h_6\ge1$ pairs.

[DENSITY4_NOH6](DENSITY4_NOH6.md) answers the slot question for every wheel pair: slots $\sigma_j=(2S_{\max}+1)u_j$ ($u_j$ distinct primes $\ge w$), with pool $j$'s positions distinct mod every other $u_{j'}$, give $h_6=h_1=0$ and cross-pool ww load $0$ (proved on paper, checked exactly on DENSITY4_RANDOM's rows), at the cost of $M$ larger by $6.7$–$52\times$ there ($\Theta(T)$ heuristically).

[DENSITY4_POISSON](DENSITY4_POISSON.md) reduces the Poisson($\mu$) bound to the factorial moments $\mathbb E[(N)_m]\le\mu^m$, proves it for $\Delta=1$, $\Delta\ge P/2$ and $w\le3$, and checks it exactly at every $P\le60$ point and on a sparse grid up to $P=256$; the [balanced-path comparison](DENSITY4_POISSON_GEN.md) proves the general case.
