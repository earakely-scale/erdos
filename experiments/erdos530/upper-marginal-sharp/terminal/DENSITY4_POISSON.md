# DENSITY4_POISSON: is $N(\Delta)$ Poisson-dominated? (Erdős #530, BOUND part P6r)

This note takes up the **[open]** item of [DENSITY4_TAIL](DENSITY4_TAIL.md): does
$$\mathbb E\,e^{\lambda N(\Delta)}\le\exp\bigl(\mu(e^\lambda-1)\bigr)\qquad(\lambda\ge0)\tag{Poi}$$
hold, where $X$ is a uniform $w$-subset of $\{0,\dots,P-1\}$, $N(\Delta)=\#\{p:p,p+\Delta\in X\}$ and $\mu=\mathbb EN=(P-\Delta)\frac{w(w-1)}{P(P-1)}$?

**Outcome.** No counterexample was found. The note
- reduces (Poi), for all $\lambda\ge0$ at once, to a $\lambda$-free factorial-moment inequality (F) [proved on paper];
- proves (F), and hence (Poi), for $\Delta=1$, for $\Delta\ge P/2$ and for $w\le3$ [proved on paper];
- verifies (F) exactly at all 70,210 points with $P\le60$ and at the 2,553 points of grid G2 ($P\in\{64,100,128,150,200,256\}$, $2\le w\le24$, 17–19 listed values of $\Delta$ per $P$; see §4) [exact computation].

The general case stays **[open]**, so Theorems 1 and 3 of DENSITY4_TAIL keep their exponents $t/2$ and $\theta/12$. Their doubled forms hold only where (Poi) is proved; see the last section.

**A warning on proof routes.** (Poi) is **false** for i.i.d. Bernoulli($q$) sites. Take one chain of three sites with $N=Y_0Y_1+Y_1Y_2$, so $\mu=2q^2$. Then $\operatorname{Var}N=2q^2-4q^4+2q^3$, which is larger than $\mu$ when $0<q<1/2$, and (Poi) fails at small $\lambda$ [proved on paper: (Poi) at second order in $\lambda$ is exactly $\operatorname{Var}N\le\mu$]. So any proof has to use the fixed size $|X|=w$. The global negative correlation of the fixed size must outweigh the positive correlation of the pairs $(p,p+\Delta)$ and $(p+\Delta,p+2\Delta)$, which share a site. Arguments that treat the residue chains as independent (Poisson sampling, or conditioning on the chain counts $k_c$ and then applying Jensen) lose exactly this.

## 1. Reduction to factorial moments

**Lemma 1 [proved on paper].** If $\mathbb E[(N)_m]\le\mu^m$ for every $m\ge2$, where $(N)_m=N(N-1)\cdots(N-m+1)$, then (Poi) holds for every $\lambda\ge0$.

*Proof.* Put $x=e^\lambda-1\ge0$. Since $N$ is bounded, $e^{\lambda N}=(1+x)^N=\sum_{m\ge0}\binom Nm x^m$ is a finite sum, so $\mathbb Ee^{\lambda N}=\sum_m\frac{x^m}{m!}\mathbb E[(N)_m]$. Also $e^{\mu x}=\sum_m\frac{x^m}{m!}\mu^m$. The terms $m=0,1$ agree ($\mathbb EN=\mu$), and for $m\ge2$ every term on the left is at most the one on the right, because $x^m\ge0$. $\square$

$$\mathbb E[(N)_m]\le\mu^m\quad\text{for all }m\ge2.\tag{F}$$

(F) at $m=2$ is $\operatorname{Var}N\le\mu$, which (Poi) itself needs. (F) is stronger than (Poi) for any single $\lambda$, but it is the natural $\lambda$-free certificate, and it is what the script checks in exact integers.

## 2. One chain is hypergeometric

Split $\{0..P-1\}$ into the $\Delta$ residue chains mod $\Delta$, of lengths $L_c\in\{\lfloor P/\Delta\rfloor,\lceil P/\Delta\rceil\}$. $N$ is the total number of adjacent selected pairs on the chains.

**Lemma 2 [proved on paper].** On a path of $L$ sites, let $S$ be a uniform $k$-subset and $A$ its number of adjacent pairs. If $k=0$ then $A=0$. If $1\le k\le L$ then $A\sim\mathrm{Hypergeometric}(L,\,k-1,\,k)$: a population of $L$ with $k-1$ marked, $k$ drawn, and $A$ the number of marked items drawn. That is,
$$\Pr[A=a]=\binom{k-1}{a}\binom{L-k+1}{k-a}\Big/\binom Lk .$$

*Proof.* Let $k\ge1$. A $k$-subset with $r\ge1$ runs has $k-r$ adjacent pairs. There are $\binom{k-1}{r-1}$ ways to split $k$ into $r$ ordered positive run lengths and $\binom{L-k+1}{r}$ ways to place $r$ runs among the $L-k$ unselected sites (density4_tail.py's count). With $a=k-r$, $\binom{k-1}{r-1}=\binom{k-1}{a}$ and $\binom{L-k+1}{r}=\binom{L-k+1}{k-a}$. $\square$

The script asserts Lemma 2 for $\Delta=1$ (one chain, $L=P$, $k=w$) against the exact distribution, for all $P\le60$ and all $w$ (37,819 probabilities).

## 3. The proved ranges

**Proposition 3 ($\Delta=1$) [proved on paper].** (F), and so (Poi), hold for $\Delta=1$ and all $P,w$.

*Proof.* Take $w\ge2$ (for $w\le1$, $N=0$). By Lemma 2, $N\sim\mathrm{HG}(P,w-1,w)$, so $N\le w-1$ and $\mathbb E[(N)_m]=0\le\mu^m$ for $m\ge w$. For $2\le m\le w-1$ the factorial moments are $\mathbb E[(N)_m]=\frac{(w-1)_m(w)_m}{(P)_m}$, with $(P)_m>0$ since $m<w\le P$. Here $\mu=\frac{w(w-1)}P$, and for each $0\le i<m\le w-1$ (so $P-i>0$),
$$\frac{(w-1-i)(w-i)}{P-i}\le\frac{(w-1)w}{P},$$
since $\frac{w-i}{P-i}\le\frac wP$ (as $w\le P$) and $w-1-i\le w-1$. Multiply over $i$. $\square$

**Proposition 4 ($\Delta\ge P/2$) [proved on paper].** (F), and so (Poi), hold when $2\Delta\ge P$.

*Proof.* Every chain has at most 2 sites, so the $n=P-\Delta$ pairs are pairwise disjoint, and $m$ distinct pairs cover $2m$ sites. Hence $N\le\min(n,\lfloor w/2\rfloor)$, and $\mathbb E[(N)_m]=0\le\mu^m$ for $m>\min(n,\lfloor w/2\rfloor)$. For $2\le m\le\min(n,\lfloor w/2\rfloor)$ (so every $i<m$ has $P-2i-1\ge P-w+1\ge1$), $\mathbb E[(N)_m]=(n)_m\frac{(w)_{2m}}{(P)_{2m}}\le n^m\Bigl(\frac{(w)_2}{(P)_2}\Bigr)^m=\mu^m$, because $\frac{(w-2i)(w-2i-1)}{(P-2i)(P-2i-1)}\le\frac{w(w-1)}{P(P-1)}$ for each $i$. $\square$

**Proposition 5 ($w\le3$) [proved on paper].** (F), and so (Poi), hold when $w\le3$.

*Proof.* If $w=2$, then $N\le1$ and $(N)_m=0$ for $m\ge2$. If $w=3$, then $N\le2$, and $N=2$ exactly when $X=\{p,p+\Delta,p+2\Delta\}$, which happens for $\max(P-2\Delta,0)$ of the $\binom P3$ sets. So $\mathbb E[(N)_2]=\frac{12(P-2\Delta)_+}{P(P-1)(P-2)}$ and $\mu^2=\frac{36(P-\Delta)^2}{P^2(P-1)^2}$. When $P>2\Delta$, we need $(P-2\Delta)P(P-1)\le3(P-\Delta)^2(P-2)$. The left side is at most $(P-\Delta)P(P-1)$, and $3(P-\Delta)(P-2)>\frac32P(P-2)\ge P(P-1)$ for $P\ge4$. $P=3$ (so $\Delta=1$) is Proposition 3. $\square$

## 4. Exact computation

[density4_poisson.py](density4_poisson.py) imports `joint` and `chain_table` from density4_tail.py **unchanged**. These give the exact distribution of $N(\Delta)$ by residue chains. It adds only `joint_trunc`, the same convolution with the subset size capped at $K=24$, which it asserts equal to `joint` at every $(P,\Delta)$ with $P\le40$ and every $k\le24$ (17,476 rows). For each point it checks the mean exactly, then (F) for **every** $2\le m\le\max N$ as the integer inequality $\binom Pw\,\mathrm{den}^m\,\mathbb E[(N)_m]\le\binom Pw\,\mathrm{num}^m$, where $\mu=\mathrm{num}/\mathrm{den}$ in lowest terms. No floats decide anything.

| grid | points | (F) checks | failures | max $\mathbb E[(N)_m]/\mu^m$, $m\ge2$ |
|---|---|---|---|---|
| G1: every $2\le P\le60$, $2\le w\le P$, $1\le\Delta<P$ | 70,210 | 829,277 | **0** | 0.98305 at $(P,w,\Delta,m)=(60,60,1,2)$ |
| G2: $P\in\{64,100,128,150,200,256\}$, 17–19 values of $\Delta$ each: the set $\{1,2,3,4,5,7,8,10,16,\lfloor P/8\rfloor,\lfloor P/5\rfloor,\lfloor P/4\rfloor,\lfloor P/3\rfloor,\lfloor P/3\rfloor+1,P/2-1,P/2,P/2+1,P-2,P-1\}$ of `deltas2` (so $\Delta=6$ and $\Delta=9$ are **not** checked; the exact lists per $P$ are in the log), $2\le w\le24$ | 2,553 | 20,997 | **0** | 0.93122 at $(64,24,1,2)$ |

[exact computation] By Lemma 1, (Poi) therefore holds at all 72,763 points, for **every** $\lambda\ge0$. That includes the task's $\lambda\in\{0.05,\dots,4\}$ and all larger $\lambda$.

The largest ratios are at $m=2$, with $w$ close to $P$ and $\Delta=1$, where $N$ is nearly deterministic: at $w=P$, $(N)_2/\mu^2=(P-2)/(P-1)$. The log reports, as information only, the float gap $\log\mathbb Ee^{\lambda N}-\mu(e^\lambda-1)$ at $\lambda\in\{0.05,0.1,0.25,0.5,1,2,3,4\}$. Its maximum is $-4.2\cdot10^{-10}$ on G1 and $-1.2\cdot10^{-12}$ on G2, both at $w=2$, $\Delta=P-1$, $\lambda=0.05$, where $N$ is a single Bernoulli($\mu$) variable and the gap is $\log(1+\mu x)-\mu x\approx-\frac12\mu^2x^2$.

**Run:** `python3 -IB density4_poisson.py > density4_poisson.log`, 13–16 s wall on one core, peak RSS 13.6 MB (`/usr/bin/time`). Two runs gave byte-identical logs (sha256 `e8efc279…`). Timing goes to stderr, not into the log.

## 5. What the doubled exponents give, and where

Where (Poi) holds, DENSITY4_TAIL's Markov step with $\lambda=\ln(t/\mu)$ gives
$$\Pr[N(\Delta)\ge t]\le e^{-\mu}\Bigl(\frac{e\mu}t\Bigr)^t\le\Bigl(\frac{e\bar\mu}t\Bigr)^t\qquad(t\ge\mu),$$
which is Theorem 1 with $t/2\to t$. In Lemma 3/Theorem 3 the same substitution turns $\theta/12$ into $\theta/6$ (using $e^{\lambda m}-1\le\frac m6(e^{6\lambda}-1)$ for $0\le m\le6$), turns $\theta/2$ into $\theta$ when $h_6=0$, and turns the exponents $12/\theta$ and $2/\theta$ in Theorem 3's $P$ into $6/\theta$ and $1/\theta$.

- [proved on paper] These doubled bounds hold for $N(\Delta)$ with $\Delta=1$, with $\Delta\ge P/2$, or with $w\le3$.
- [exact computation] They also hold at the 72,763 grid points above.
- [open] They are **not** proved for Theorem 3 as used. Theorem 3 needs (Poi) for every pool $j'$ at its $\Delta_{j'}$, with $P$ in the thousands or more and $w$ up to $T$, which is outside both the proved ranges and the grid. So DENSITY4_TAIL's required-$P/T$ table is **not** recomputed here: the task asks for that only if (Poi) is proved. A conditional recomputation would only restate the table with $(36kw^2)^{12/\theta}$ replaced by $(36kw^2)^{6/\theta}$.

## Claims

- [proved on paper] Lemma 1 ((F) ⇒ (Poi) for all $\lambda\ge0$); Lemma 2 (one chain with $k\ge1$ sites is $\mathrm{HG}(L,k-1,k)$, and $A=0$ for $k=0$); Propositions 3–5 ((Poi) for $\Delta=1$, for $\Delta\ge P/2$, for $w\le3$); (Poi) fails for i.i.d. Bernoulli sites on a 3-chain with $0<q<1/2$.
- [exact computation] (F), hence (Poi) for all $\lambda\ge0$, at every point of G1 ($P\le60$) and G2 ($P\le256$, $w\le24$); Lemma 2 at $\Delta=1$, $P\le60$.
- [heuristic] The fixed size $w$ is what makes (Poi) true. This is supported by the Bernoulli failure and by the margin $1-\max\mathbb E[(N)_m]/\mu^m=1/59\approx0.0169$ on G1 (attained at $P=w=60$, $\Delta=1$, $m=2$; about $0.069$ on G2).
- [open] (F) or (Poi) for general $2\le\Delta<P/2$ and $w\ge4$. A natural route is the conditional form: given the chain counts $k_c$ (multivariate hypergeometric), the chain counts $N_c$ are independent, with $N_c=0$ if $k_c=0$ and $N_c\sim\mathrm{HG}(L_c,k_c-1,k_c)$ if $k_c\ge1$; for $k_c\ge1$ and $a\le k_c-1$, $\mathbb E[(N_c)_a\mid k_c]=\frac{(k_c-1)_a(k_c)_a}{(L_c)_a}$, and for $a\ge1$ the moment is $0$ when $a>k_c-1$, in particular for every $a\ge1$ when $k_c=0$ (the order-zero moment is $1$ for every $k_c$). One would need the negative correlation of the $k_c$ to absorb the convexity in $k_c$. The doubled exponents of DENSITY4_TAIL Theorems 1/3 outside the proved ranges also remain open.
