# DENSITY4_HDIST_BOUND: the $\sum1/\sigma$ bound on the $h_6\ge1$ fraction, proved under the uniform-positions model (Erdős #530, BOUND part P6π)

[DENSITY4_HDIST_SEEDS](DENSITY4_HDIST_SEEDS.md) proved (Lemma 1) that $h_6(\pi)=\#\{j'\ne j:\sigma_{j'}\mid\delta\}$ for a wheel pair $\pi$ of pool $j$ with difference $\delta>0$. Its estimate of the $h_6\ge1$ fraction by $\overline{\sum_{j'\ne j}1/\sigma_{j'}}$ was only [heuristic]. This note proves that estimate, with explicit error terms, under the uniform-positions model of DENSITY4_PROOF Lemma 5. It also gives a tail bound and a deterministic bound on $\max h_6$, and checks all of them on 21 logged rows: the 16 of DENSITY4_HDIST_SEEDS and the 5 $L=6$, $k=8$ rows (seeds 1–5) of DENSITY4_HDIST_K8 (P6κ).

**Answer.**
- **[proved on paper] Theorem 1.** Under the model, $\mathbb E[\text{fraction of wheel pairs with }h_6\ge1]\le\frac1k\sum_j\Big[\frac{6(w-1)}{6w-1}\sum_{j'\ne j}\frac{A_{jj'}}{36}\Big(\frac{\gamma_{jj'}}{\sigma_{j'}}+\frac2P\Big)+\frac{b_j}{3(6w-1)}\Big]$. Here $\gamma_{jj'}=\gcd(\sigma_j,\sigma_{j'})$, $A_{jj'}\le36$ and $b_j\le15$ are defined below. When the slots are pairwise coprime, $A_{jj'}=36$ and this is $\le\overline{\sum_{j'\ne j}1/\sigma_{j'}}+2(k-1)/P+\max_jb_j/(3(6w-1))$.
- **[proved on paper] Theorem 2 (deterministic).** Every wheel pair of pool $j$ has $h_6\le t^*_j$, the largest $|J|$ over $J\subseteq[k]\setminus\{j\}$ with $\operatorname{lcm}(\sigma_{j'}:j'\in J)\le\sigma_j(P-1)+S_j$. For pairwise coprime slots this gives $\max h_6\le\min\big(k-1,\lfloor\ln(\sigma_{\max}P)/\ln\sigma_{\min}\rfloor\big)$.
- **[proved on paper] Theorem 3 (tail).** $\Pr_\pi[h_6(\pi)\ge t]$ for a uniform wheel pair, and by Markov $\Pr[\max h_6\ge t]$, are bounded by an explicit sum $U_t$ over $t$-sets of other pools (formula below). For pairwise coprime slots, $U_t/\#\text{pairs}\le\binom{k-1}{t}(\sigma_{\min}^{-t}+2/P)+\max_j\beta^{(t)}_j/(3(6w-1))$, where $\beta^{(t)}_j=\sum_{|J|=t}\#\{d<d'\in D_j:\operatorname{lcm}_J\mid d'-d\}\le15\binom{k-1}t$.
- **[exact computation]** On all 21 rows (16 of DENSITY4_HDIST_SEEDS, 5 $k=8$ rows of DENSITY4_HDIST_K8) the exact model expectation is at most the bound of Theorems 1 and 3 for every $t$, and measured $\max h_6\le t^*$. The measured fraction lies within $|z|\le1.69$ model standard deviations of the exact model expectation. Measured$/U_1$ is $0.640$–$1.036$. The gcd term explains all eight rows where the measured fraction overshot $\sum1/\sigma$ by more than 10% (for example $L=6$, $k=2$, seed 4: slots $63,123$ with $\gamma=3$, fraction $0.01495$, $\sum1/\sigma=0.01200$, exact model $0.01494$).
- **[proved on paper] The gcd factor cannot be dropped: $\overline{\sum1/\sigma}$ does not control the fraction in general.** (Example from north-wren's review.) Take odd $q>1000$, slots $q$ and $3q$, with rulers $A\cup\{(q-1)/2\}$ and $16A\cup\{(3q-1)/2\}$ for $A=\{0,1,3,7,15\}$. Each ruler is Sidon, and their positive differences are disjoint. Every equal-mark pair $(p,d),(p',d)$, $p\ne p'$, of the slot-$3q$ pool has $\delta=3q(p'-p)$, which $q$ divides. So **in every layout** the $h_6\ge1$ fraction is at least $6\binom w2/\big(2\binom{6w}2\big)\to1/12$, while $\overline{\sum1/\sigma}=2/(3q)$. The log checks this at $q=1001$, $P=2000$, $w=20$: the exact model fraction is $0.106$, the floor is $0.0798$, and $\overline{\sum1/\sigma}=0.00067$.
- **[open]** None of this gives an $O(k/S)$ fraction or $\max h_6<k-1$ for the construction as drawn. *Only for pairwise coprime slots* (all $\gamma_{jj'}=1$) with $S_{(i)}\ge15i$ (DENSITY4_PROOF Part 1) is Theorem 1's bound $\frac{6(w-1)}{6w-1}\overline{\sum1/\sigma}+\frac{2(k-1)}P+\frac{\max_jb_j}{3(6w-1)}\le\frac{H_{k}}{30}+\frac{2(k-1)}P+\frac{5}{6w-1}$ (using $\sigma_{(i)}>2S_{(i)}\ge30i$ and $b_j\le15$). In general, each $j'$ term carries the factor $A_{jj'}\gamma_{jj'}/36\le\gamma_{jj'}$, and by the example above the fraction can be $\Theta(1)$ however small $\overline{\sum1/\sigma}$ is. In row $L=8$, $k=4$, seed 4, $t^*=3=k-1$ because the slots $63,213,363$ share the factor 3. A bound below $k-1$ needs slots with no small common multiples (for example DENSITY4_HFREE's distinct primes).

## 1. Model and notation

Notation is DENSITY4_HDIST's. Pool $j$ has ruler $D_j=\{0=d_0<\dots<d_5=S_j\}$, slot $\sigma_j=2S_j+1$, and $w$ positions $\mathrm{pos}_j\subseteq\{0,\dots,P-1\}$. Its wheel sites are $\omega_j+\sigma_jp+d$ for $p\in\mathrm{pos}_j$ and $d\in D_j$; only differences matter. Pool $j$ has $\binom{6w}2=15w+36\binom w2$ wheel pairs:
- the **same-position** pairs $(p,d),(p,d')$ with $d<d'$, where $\delta=d'-d\in[1,S_j]$;
- the **two-position** pairs $(p,d),(q,d')$ with $p<q$ and any $d,d'\in D_j$, where $\delta=\sigma_jg+c$ with $g=q-p\in[1,P-1]$ and $c=d'-d\in[-S_j,S_j]$, so $\delta>0$.

**Model (DENSITY4_PROOF Lemma 5's, applied to the pool that owns the pair).** For each $j$, $\mathrm{pos}_j$ is a uniform $w$-subset of $\{0,\dots,P-1\}$, independent of $D_j$ and of every slot $\sigma_{j'}$, and the $\mathrm{pos}_j$ are independent across $j$. By Lemma 1 of DENSITY4_HDIST_SEEDS, $h_6$ of a pool-$j$ pair depends only on $\mathrm{pos}_j$, $D_j$ and the other slots. So the other pools' positions play no role. *Where the seeded script differs:* `density4_random.make_pool` draws $D_j$ and then `pos_j = sorted(rng.sample(range(P), w))` from one seeded stream, and later pools' rulers come from the same stream. So $\mathrm{pos}_j$ is a uniform $w$-subset, but the independence of $\mathrm{pos}_j$ from the slots $\sigma_{j'}$, $j'>j$, is a modelling assumption, not a fact about the run. Each row is also one sample, not an expectation. *Selection:* density4_seeds.py (`row`, lines 117–123) scans its $(hh,P)$ grid and keeps the **first layout that passes** `classify`. So even the uniformity of $\mathrm{pos}_j$ is not established for the rows as logged: they are drawn conditional on that selection, and the model ignores that conditioning.

Define for pool $j$, a modulus $M$ and $\gamma=\gcd(\sigma_j,M)$:
- $A_j(M)=\#\{(d,d')\in D_j^2:\gamma\mid d'-d\}$ (out of 36; the 6 pairs $d=d'$ always count). Write $A_{jj'}=A_j(\sigma_{j'})$ and $\gamma_{jj'}=\gcd(\sigma_j,\sigma_{j'})$.
- $b_j=\#\{d<d'\text{ in }D_j:\ \sigma_{j'}\mid d'-d\text{ for some }j'\ne j\}\le15$. This is $0$ when every other slot exceeds $S_j$ (DENSITY4_HDIST_SEEDS Lemma 1(b)).
- $\delta^{\max}_j=\sigma_j(P-1)+S_j$, the largest pool-$j$ difference.

## 2. Proofs ([proved on paper])

**Lemma A (gap law).** For a uniform $w$-subset $X$ of $\{0,\dots,P-1\}$ and $1\le g\le P-1$: $\mathbb E\,\#\{(p,q)\in X^2:q-p=g\}=(P-g)\frac{w(w-1)}{P(P-1)}$.

*Proof.* There are $P-g$ pairs $(p,p+g)$ in the range, and each lies in $X$ with probability $\binom{P-2}{w-2}/\binom Pw=\frac{w(w-1)}{P(P-1)}$. $\square$

**Lemma B (one residue class).** For $m\ge1$ and any residue $r$: $\Sigma:=\sum_{1\le g\le P-1,\ g\equiv r\ (m)}(P-g)\le\frac{P(P-1)}{2m}+(P-1)$. If $m\ge P-1$, then $\Sigma\le P-1$.

*Proof.* Let $g_0<g_1<\dots$ be the terms. For $i\ge1$, the $m$ integers in $(g_{i-1},g_i]$ lie in $[1,P-1]$, these blocks are disjoint, and $P-g_i\le P-g$ on the block. So $\sum_{i\ge1}(P-g_i)\le\frac1m\sum_{g=1}^{P-1}(P-g)=\frac{P(P-1)}{2m}$. Also $P-g_0\le P-1$. If $m\ge P-1$, two terms would differ by at least $P-1$ inside $[1,P-1]$, which is impossible. So there is at most one term. $\square$

**Lemma C (divisibility count).** For a modulus $M\ge1$ with $\gamma=\gcd(\sigma_j,M)$, write $N_j(M)$ for the number of two-position pairs of pool $j$ with $M\mid\delta$. Then $\mathbb E\,N_j(M)\le A_j(M)\binom w2\big(\frac{\gamma}{M}+\frac2P\big)$. If $M/\gamma\ge P-1$, the bound improves to $A_j(M)\binom w2\frac2P$. If $M>\delta^{\max}_j$, then $N_j(M)=0$.

*Proof.* Fix $(d,d')$, so $c=d'-d$ is fixed. The congruence $\sigma_jg\equiv-c\pmod M$ is solvable iff $\gamma\mid c$, and its solutions form one class mod $m=M/\gamma$. By Lemma A, the expected number of position pairs with a gap $g$ in that class is $\frac{w(w-1)}{P(P-1)}\Sigma$. Lemma B gives at most $\frac{w(w-1)}{P(P-1)}\big(\frac{P(P-1)}{2m}+P-1\big)=\binom w2\big(\frac\gamma M+\frac2P\big)$, or $\binom w2\frac2P$ if $m\ge P-1$. Sum over the $A_j(M)$ pairs $(d,d')$ with $\gamma\mid c$. The last claim holds because $0<\delta\le\delta^{\max}_j$. $\square$

**Theorem 1.** $\mathbb E\,\#\{\text{pool-}j\text{ pairs with }h_6\ge1\}\le wb_j+\binom w2\sum_{j'\ne j}A_{jj'}\big(\frac{\gamma_{jj'}}{\sigma_{j'}}+\frac2P\big)$.

*Proof.* By Lemma 1 of DENSITY4_HDIST_SEEDS, $h_6\ge1$ iff some $\sigma_{j'}$, $j'\ne j$, divides $\delta$. The same-position pairs are deterministic: each of the $w$ positions contributes $b_j$. For the two-position pairs, use the union bound over $j'$ and Lemma C with $M=\sigma_{j'}$. $\square$

Dividing by $\binom{6w}2=3w(6w-1)$ and using $36\binom w2/\binom{6w}2=\frac{6(w-1)}{6w-1}<1$ gives the fraction form in the Answer. With $\gamma_{jj'}=1$, $A_{jj'}=36$ for every $j'$, and the main term is $\frac{6(w-1)}{6w-1}\sum_{j'\ne j}\frac1{\sigma_{j'}}$. That is the [heuristic] column of DENSITY4_HDIST_SEEDS. The error terms are $\frac{2(k-1)}P$ and $\frac{b_j}{3(6w-1)}$. A shared factor $\gamma_{jj'}>1$ multiplies the $j'$ term by $A_{jj'}\gamma_{jj'}/36$, which can exceed 1. For example, $D_j$ with $A=18$ and $\gamma=3$ gives $1.5$.

**Theorem 2 (deterministic, every layout).** If a pool-$j$ pair has $h_6=t$ through the set $J$, then $\operatorname{lcm}_J:=\operatorname{lcm}(\sigma_{j'}:j'\in J)$ divides $\delta\le\delta^{\max}_j$ (DENSITY4_HDIST_SEEDS Lemma 1(c)). So $h_6\le t^*_j:=\max\{|J|:J\subseteq[k]\setminus\{j\},\ \operatorname{lcm}_J\le\delta^{\max}_j\}$. If the slots are pairwise coprime, then $\operatorname{lcm}_J=\prod_J\sigma_{j'}\ge\sigma_{\min}^{|J|}$ and $\delta^{\max}_j<\sigma_{\max}P$. So $t^*\le\lfloor\ln(\sigma_{\max}P)/\ln\sigma_{\min}\rfloor$. This matches DENSITY4_HFREE's bound for prime slots. $\square$

**Theorem 3 (tail).** Define
$$U^{(j)}_t=\sum_{\substack{J\subseteq[k]\setminus\{j\},\ |J|=t\\ \operatorname{lcm}_J\le\delta^{\max}_j}}\Big[A_j(\operatorname{lcm}_J)\binom w2\,\varepsilon_J+w\,\#\{d<d'\in D_j:\operatorname{lcm}_J\mid d'-d\}\Big],$$
where $\varepsilon_J=\frac{2}{P}$ if $\operatorname{lcm}_J/\gamma_J\ge P-1$, and otherwise $\varepsilon_J=\frac{\gamma_J}{\operatorname{lcm}_J}+\frac2P$, with $\gamma_J=\gcd(\sigma_j,\operatorname{lcm}_J)$. Let $U_t=\sum_jU^{(j)}_t$. Then $\mathbb E\,\#\{\text{pairs with }h_6\ge t\}\le U_t$. So $\Pr_\pi[h_6(\pi)\ge t]\le U_t/(k\binom{6w}2)$ for a uniformly chosen wheel pair, and $\Pr[\max h_6\ge t]\le\min(1,U_t)$ by Markov.

*Proof.* $h_6\ge t$ iff $\operatorname{lcm}_J\mid\delta$ for some $t$-set $J$. Apply the union bound over $J$, Lemma C with $M=\operatorname{lcm}_J$ for the two-position pairs (the terms with $\operatorname{lcm}_J>\delta^{\max}_j$ vanish), and a direct count for the same-position pairs. $\square$

For pairwise coprime slots, $\gamma_J=1$, $A_j=36$ and $\operatorname{lcm}_J\ge\sigma_{\min}^t$, which gives the corollary in the Answer. *Caveat:* the $2/P$ boundary term makes the Markov bound on $\max h_6$ weak at these sizes. In every row $\min(1,U_t)=1$ for each $t\le t^*$. So for $\max h_6$ only Theorem 2 has force here. For example, in row $L=8$, $k=4$, seed 4, $U_3=11.7$, while the exact model expectation of $N_3=\#\{h_6\ge3\}$ is $0.330$. Markov gives only the upper bound $\Pr[N_3>0]\le\mathbb E N_3=5898700/17894191\le0.32965$ (rounded up). The exact model variance $\operatorname{Var}N_3=0.328157$ and the second-moment inequality $\Pr[N>0]\ge\mathbb E[N]^2/\mathbb E[N^2]$ give $\Pr[N_3>0]\ge0.24876$ (rounded down) [exact computation; the log prints both bounds, rounded outwards, for every row and $t$]. So under the model the event that **at least one** pair has $h_6\ge3$ (one such pair was found there) has probability in $[0.24876,0.32965]$. (The variance at threshold $t$ uses the same `variance` function, with $f_t(g)=\#\{(d,d'):h(g,d'-d)\ge t\}$.)

## 3. Check on the logged rows ([exact computation])

[density4_hdist_bound.py](density4_hdist_bound.py) imports `density4_hdist`, `density4_hdist_seeds` (for `chosen_rows`, `div_hist`, `ROWS`, `SEEDS`, `HH`), `density4_hdist_k8` (for `chosen_k8`, `L`, `K`) and `density4_random` unchanged. It rebuilds the 16 rows exactly as density4_hdist_seeds does and asserts $S$ and $R$ against density4_seeds.log, and rebuilds the 5 $k=8$ rows from P6κ's accepted layouts (the `chosen:` lines of density4_hdist_k8_choose.log and density4_hdist_k8_choose_s345.log) with the same $S$, $R$ assertions. For each row it computes:
- **measured:** the $h_6$ histogram over every wheel pair, from `div_hist`. That function counts Lemma 1's quantity, and density4_hdist_seeds asserts that it equals `pair_stats`'s $h_6$ histogram.
- **exact:** the model expectation $\mathbb E\#\{h_6\ge t\}$, as an exact `Fraction`. It sums $(P-g)\frac{w(w-1)}{P(P-1)}$ over every gap $g$ and mark pair $(d,d')$ with $\#\{j':\sigma_{j'}\mid\sigma_jg+c\}\ge t$, plus the same-position count.
- **$U_t$** of Theorems 1 and 3, $t^*_j$ of Theorem 2, and the exact model standard deviation of $\#\{h_6\ge1\}$. The variance uses $\pi_r=(w)_r/(P)_r$ and the shared-vertex decomposition in `variance`. That function was checked against full enumeration for $(P,w)=(7,2),(8,3),(9,4),(10,5)$ with random weights; this check was done by hand and is not in the log.

Assertions (all pass): exact $\le U_t$ for every $t$ and row (a numerical check of the proofs); measured per-pool $\max h_6\le t^*_j$ (Theorem 2 is deterministic); and measured $\#\{h_6\ge1\}\le U_1+4\,\mathrm{sd}$. The last one is a check on the seeded sample, not a theorem. By Cantelli's inequality it fails with probability at most $1/17$ per row under the model.

| $L$ | $k$ | seed | $P$ | measured | exact model | $U_1$/pairs | $\overline{\sum1/\sigma}$ [heur.] | meas./$U_1$ | max $h_6$ | $t^*$ | $z$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 | 2 | 3258 | 0.012203 | 0.011970 | 0.012614 | 0.012329 | 0.967 | 1 | 1 | +0.36 |
| 6 | 2 | 3 | 3258 | 0.012870 | 0.011780 | 0.012424 | 0.012134 | 1.036 | 1 | 1 | +1.69 |
| 6 | 2 | 4 | 4608 | 0.014946 | 0.014935 | 0.015155 | 0.012002 | 0.986 | 1 | 1 | +0.01 |
| 6 | 2 | 5 | 9216 | 0.013870 | 0.013962 | 0.014189 | 0.014342 | 0.977 | 1 | 1 | −0.13 |
| 6 | 4 | 2 | 18432 | 0.024060 | 0.024650 | 0.025150 | 0.025045 | 0.957 | 2 | 3 | −0.84 |
| 6 | 4 | 3 | 3258 | 0.024355 | 0.024627 | 0.026705 | 0.025559 | 0.912 | 2 | 2 | −0.40 |
| 6 | 4 | 4 | 6516 | 0.023830 | 0.023656 | 0.024763 | 0.024487 | 0.962 | 2 | 3 | +0.26 |
| 6 | 4 | 5 | 9216 | 0.025227 | 0.025616 | 0.026515 | 0.023578 | 0.951 | 2 | 3 | −0.45 |
| 8 | 2 | 2 | 23170 | 0.011880 | 0.011961 | 0.012053 | 0.012134 | 0.986 | 1 | 1 | −0.22 |
| 8 | 2 | 3 | 5792 | 0.015323 | 0.015063 | 0.015434 | 0.014840 | 0.993 | 1 | 1 | +0.55 |
| 8 | 2 | 4 | 5792 | 0.012014 | 0.012526 | 0.012898 | 0.012268 | 0.932 | 1 | 1 | −1.18 |
| 8 | 2 | 5 | 23170 | 0.014485 | 0.014309 | 0.014349 | 0.012441 | 1.009 | 1 | 1 | +0.33 |
| 8 | 4 | 2 | 32768 | 0.030332 | 0.030578 | 0.031098 | 0.026958 | 0.975 | 2 | 3 | −0.53 |
| 8 | 4 | 3 | 11585 | 0.027962 | 0.028435 | 0.029256 | 0.023703 | 0.956 | 2 | 3 | −0.95 |
| 8 | 4 | 4 | 23170 | 0.030811 | 0.030195 | 0.030795 | 0.024501 | 1.001 | **3** | 3 | +1.18 |
| 8 | 4 | 5 | 32768 | 0.025878 | 0.025799 | 0.026167 | 0.026116 | 0.989 | 2 | 3 | +0.20 |
| 6 | 8 | 1 | 9216 | 0.037469 | 0.038373 | 0.040447 | 0.037319 | 0.926 | 2 | 3 | −1.32 |
| 6 | 8 | 2 | 9216 | 0.052338 | 0.052500 | 0.055845 | 0.034160 | 0.937 | **3** | 3 | −0.26 |
| 6 | 8 | 3 | 26066 | 0.035764 | 0.034820 | 0.035915 | 0.034932 | 0.996 | 2 | 3 | +1.48 |
| 6 | 8 | 4 | 18432 | 0.048057 | 0.047893 | 0.057156 | 0.036695 | 0.841 | 4 | 5 | +0.19 |
| 6 | 8 | 5 | 26066 | 0.063285 | 0.062915 | 0.098833 | 0.035277 | 0.640 | 4 | 5 | +0.49 |

($z=(\text{measured}-\text{exact})/\mathrm{sd}$ for the count $\#\{h_6\ge1\}$.)

Reading:
- The exact model value tracks the measured fraction to within $|z|\le1.69$ on all 21 rows. So, at these sizes, the seeded construction behaves like the model, even though the independence assumption is not literally met.
- In 3 of 21 rows (all $k\le4$) the measured fraction exceeds $U_1$ (by at most $3.6\%$). This is sampling fluctuation above an expectation bound: $(\text{measured}-U_1)/\mathrm{sd}\le+0.69$ in every row. It is not a failure of Theorem 1.
- Eight rows have a measured fraction more than $10\%$ above $\overline{\sum1/\sigma}$. All eight have a slot pair sharing a factor, and the exact model absorbs the overshoot.

  | row | measured/$\overline{\sum1/\sigma}$ | shared factor |
  |---|---|---|
  | $L=6$, $k=2$, seed 4 | $1.245$ | $\gamma=3$: $63,123$ |
  | $L=8$, $k=2$, seed 5 | $1.164$ | $\gamma=3$: $63,111$ |
  | $L=8$, $k=4$, seed 2 | $1.125$ | $\gamma=5$: $45,335$ |
  | $L=8$, $k=4$, seed 3 | $1.180$ | $\gamma=3$: $63,123,339$ |
  | $L=8$, $k=4$, seed 4 | $1.258$ | $\gamma=3$: $63,213,363$ |
  | $L=6$, $k=8$, seed 2 | $1.532$ | $59\mid649$; $\gamma=5$: $125,555$; $\gamma=3$: $555,723$ |
  | $L=6$, $k=8$, seed 4 | $1.310$ | $\gamma=11$: $55,341,517$; $\gamma=5$: $55,235,425$; $\gamma=47$: $235,517$; $\gamma=17$: $425,663$ |
  | $L=6$, $k=8$, seed 5 | $1.794$ | $123\mid615$, $205\mid615$; $\gamma=3$: $123,411,573,615$; $\gamma=5$: $205,365,615$ |

  The factor is $A_{jj'}\gamma_{jj'}/36$. In the last row it is $14\cdot3/36$, $18\cdot3/36$ and $20\cdot3/36$ for pools 0, 2 and 3 with their $\gamma=3$ partners; the log prints $(\sigma_{j'},\gamma,A)$ per pool. This is the gcd effect seen in P6κ. In the $k=8$ seeds 2 and 5 one slot divides another ($59\mid649$, $123\mid615$, $205\mid615$): that is the mechanism of the $q,3q$ example, where the equal-mark pairs of the larger pool are hits in every layout. These are also the rows where $U_1$ is loosest (measured$/U_1=0.937$ and $0.640$; in seed 4, $0.841$), because there $A_{jj'}\gamma_{jj'}/36$ is a union bound over overlapping divisibility events.
- The one row above $\overline{\sum1/\sigma}$ by $6\%$ with coprime slots ($L=6$, $k=2$, seed 3) is a $+1.69$ sd sample.
- $t^*$ is $k-1$ in most $k=4$ rows. Theorem 2 rules out $h_6=3$ only in row $L=6$, $k=4$, seed 3, where all slots are coprime and $\sigma_{\min}=53$ with $P=3258$. In the $L=8$, $k=4$, seed 4 row, $t^*=3$ is attained. In the $k=8$ rows $t^*=3,3,3,5,5$ (seeds 1–5) against measured maxima $2,3,2,4,4$, so $t^*$ is attained in seed 2 and is far below $k-1=7$ in all five.

P6κ (t-5835d18e64) has landed (commit 8d5dec23 is in this branch's base), so its five $L=6$, $k=8$ rows are included above, as the task asks.

## Claims

- [proved on paper] Lemmas A–C and Theorems 1–3 under the model of §1. The constants are explicit: the $2/P$ boundary term, the $b_j/(3(6w-1))$ same-position term, the $A_{jj'}\gamma_{jj'}/36$ gcd factor, and the factor $6(w-1)/(6w-1)<1$.
- [exact computation] The table above. In all 21 rows: exact model $\le U_t$ for every $t$; measured $\max h_6\le t^*$; and measured count $\le U_1+4$ sd.
- [exact computation, not in the log] `variance` agrees with full enumeration on four small $(P,w)$.
- [modelling assumption] The uniformity of $\mathrm{pos}_j$ and its independence from later pools' slots. The seeded script satisfies neither literally: later rulers come from the same stream, and density4_seeds.py:117–123 keeps the first passing layout, so the logged rows are conditioned on that selection. The $z$ column measures how far each run is from the model.
- [proved on paper + exact computation] The gcd example (slots $q,3q$): the fraction is $\ge6\binom w2/(2\binom{6w}2)\to1/12$ in every layout, while $\overline{\sum1/\sigma}=2/(3q)$. So Theorem 1's gcd factor is necessary.
- [exact computation] Row $L=8$, $k=4$, seed 4: $0.24876\le\Pr[N_3>0]\le0.32965$ under the model (second moment and Markov, rounded outwards; exactly $\mathbb E N_3=5898700/17894191=0.3296433$), where $N_3>0$ is the event that at least one pair has $h_6\ge3$.
- [open] An $O(k/S)$ fraction. For pairwise coprime slots, Theorem 1 gives $\frac{6(w-1)}{6w-1}\overline{\sum1/\sigma}$ plus the explicit errors $2(k-1)/P$ and $\max_jb_j/(3(6w-1))$, which is $\le H_k/30+\dots$ for $S_{(i)}\ge15i$. With shared factors no bound in terms of $\overline{\sum1/\sigma}$ alone holds (gcd example). Also open: $\max h_6<k-1$ for the construction as drawn, and a useful Markov bound on $\max h_6$ (the $2/P$ term dominates $U_t$ at these $P$).

## Reproducing

`python3 -IB density4_hdist_bound.py > density4_hdist_bound.log`: 3 min 28 s wall on a shared host (5 min 14 s at higher load); brisk-tern measured about 22 MB peak RSS for the 16-row revision. It is deterministic, and the log has sha256 `fad57602690d8071…`. Revision 3 adds the 5 $k=8$ rows (and the `all 21 rows` summary), changes the header line, and prints the $\Pr[N_t>0]$ interval rounded outwards (one last-digit change from revision 2: $0.32964\to0.32965$, and lower ends rounded down). The 16 rows' other lines are unchanged from revision 2 (sha `f8aa88f0…`), which only added lines to revision 1 (sha `e71f39fc…`).
