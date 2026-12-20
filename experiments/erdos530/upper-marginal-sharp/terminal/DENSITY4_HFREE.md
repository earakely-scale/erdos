# DENSITY4_HFREE: a slot layout with $k$-free average $H_j(\delta)$ (Erdős #530, BOUND part P6l)

This note handles item 1 of "What is missing" in [DENSITY4_PROOF](DENSITY4_PROOF.md). It looks for a $k$-free bound on $H_j(\delta)=\sum_{j'\ne j,\ \Delta_{j'}\ge1}m_{j'}(e_{j'}(\delta))$ by choosing the layout. It does **not** close P6 and does **not** prove $P=O(T)$.

**Summary.**

- **Layout B** keeps Lemma 1's greedy rulers and gives pool $j$ the slot $\sigma_j=$ the $j$-th prime above $2S$, $S=\max_jS_j$. The current layout A has $\sigma_j=2S_j+1$. The **maximum-slot ratio** $\sigma_{\max}/(2S+1)$ is $\le1.118$ for $k\le200$ [exact computation]. This is a ratio of slots, not of hosts: $M$ also depends on the random positions and record regions (§1).
- **[proved on paper]** In layout B the $\Delta=0$ event of DENSITY4_GAP0 cannot happen, and same-position wheel pairs carry no cross-pool ww load at all (Prop. 1). The number of $m=6$ pools is at most $\lfloor\ln(\sigma_{\max}P)/\ln\sigma_{\min}\rfloor$ (Prop. 2). The average of $H$ over $\Delta\in[1,P-1]$ is below $1.2+36k/(P-1)$ (Prop. 3), a constant only while $k/(P-1)$ is bounded. In layout A the computed means grow with $k$ (0.56 → 2.21 for $k=2..32$).
- **[proved on paper]** Theorem 3's union bound only needs the $m$-weighted histogram of $H$ over the realisable $(\Delta,e)$, not a bound on every $\delta$ (Prop. 5). A CRT count bounds that histogram's tail $k$-free, but only for $c\le t^*(P,k)$ pools (Prop. 4).
- **[exact computation]** For the nine $k\in\{2,3,4,6,8,12,16,24,32\}$ and $P\in\{4608,9216,65536,204800\}$: in layout B, $\max H$ is $6$ at $k=2$, $12$–$18$ at $k=3..6$, and $13$–$15$ for $k=8..32$. Its mean is $0.24$–$0.40$. In layout A, $\max H$ goes up to $33$ and the mean to $2.21$ at $k=32$.
- **Large $P$:** if $P>d/\sigma_{\min}$ with $d=\prod_i\sigma_i$, then $\delta=d$ is realisable with $e=0$ in every pool, so $\max H=6(k-1)$ exactly (Remark after Prop. 2). A $k$-free $\max H$ can only hold for $P$ below that, e.g. $P\le\sigma_{\min}^{t}$ with $t$ fixed.
- **[open]** A proved $k$-free bound on $\max_\delta H_j(\delta)$ in layout B for $P\le\sigma_{\min}^t$, $t$ fixed. The data are flat in $k$ from $k=8$ to $32$, but $\max H$ still rises with $P$ at small $k$ (12 → 18 at $k=4$).

Notation is DENSITY4_PROOF's: ruler $D_j$, $S_j=\max D_j$, $E_j=\{0\}\cup\pm\mathrm{diff}(D_j)$ (31 values, with $m_j(0)=6$ and $m_j(\pm d)=1$, so $\sum_{e\in E_j}m_j(e)=36$), and wheel-pair differences $\delta=\sigma_j\Delta+e$, $e\in E_j$, with $1\le\Delta\le P-1$, or $\Delta=0$ and $e>0$ (same position). Also $c_j(\delta)=\#\{j'\ne j:\Delta_{j'}\ge1,\ m_{j'}\ge1\}$, $h_6=\#\{j':\Delta_{j'}\ge1,\ e_{j'}=0\}$ and $h_1=c-h_6$, so $H=h_1+6h_6$.

## 1. The layout

**Layout B.** Take the rulers $D_1,\dots,D_k$ of DENSITY4_PROOF Lemma 1 (greedy, $15k\le S\le150k-34$; [density4_rulers.py](density4_rulers.py), imported unchanged). Let $S=\max_jS_j$ and let $\sigma_1<\dots<\sigma_k$ be the first $k$ primes $>2S$. Pool $j$'s wheel sites are $\omega_j+\sigma_jp+d$, $p\in\mathrm{pos}_j$, $d\in D_j$.

**What changes in DENSITY4_RANDOM.**

- *Slot:* $\sigma_j$ instead of $2S_j+1$. In DENSITY4_RANDOM (`make_pool`), $\mathrm{width}_j$ is the largest site of pool $j$, i.e. $\max(\text{top of record region},\ \omega_j+\sigma_j\max\mathrm{pos}_j+S_j)$, where $\omega_j$ sits above the record region (whose radius is drawn by `draw_region`); $R=2\max_j\mathrm{width}_j+1$ and $M$ is the largest host site. Only the wheel term changes, and only through $\sigma_j$. **The number $1.1177$ is the maximum-slot ratio** $\max_{k\le200}\sigma_{\max}/(2S+1)$ ([exact computation], last lines of the log). It is not a bound on $M_B/M_A$: the widths also depend on the random $\mathrm{pos}_j$ and region radii, and for pools with $S_j<S$ the per-pool ratio $\sigma_j/(2S_j+1)$ is larger. (Example from review: $k=2$, $P=204800$, $w=33$, positions $\{0,\dots,31,P-1\}$ vs $\{0,\dots,32\}$ and region radii 273766 vs 903673 give $M_A=172485380$, $M_B=614851348$, a factor 3.565, with slot factor $151/147$.) Comparing layouts at equal $\mathrm{pos}_j$, $\omega_j$ and with $\max\mathrm{pos}_j$ near $P-1$, the wheel term dominates and the host scales by about the maximum-slot ratio. **[heuristic]** By the prime number theorem the first $k$ primes above $x=2S$ end near $x+k\ln x$, so the factor is about $1+k\ln(2S)/(2S)\approx1+\ln(2S)/88$ with the greedy's $S\approx44k$. That is $1.11$ at $k=200$, matching the log, but it grows like $\ln k$. So, at equal positions and regions, layout B moves about a $(1+O(\ln k)/88)^{1/3}$ factor into $t/(MV)^{1/3}$; this is small at any computable $k$ but not $k$-free. Only the computed slot ratio is claimed.
- *Uniqueness of $\delta=\sigma\Delta+e$:* within pool $j$, $\sigma_j>2S\ge2S_j$, so $\delta=\sigma_j\Delta+e$ with $|e|\le S_j$ is unique, as in DENSITY4_PROOF Lemma 3. For another pool $j'$, residues with $S_{j'}<|e'|\le\sigma_{j'}/2$ now exist; they have $m_{j'}=0$ (no ww pair of pool $j'$ has that difference), so Lemma 3's formula $\mathrm{ww}_{j'}(\delta)=m_{j'}(e')N_{j'}(\Delta')$ is unchanged.
- *Rulers in a window $[c_0k,ck]$*, as the task suggests, are not needed: in layout B the average of $m_{j'}$ is $36/\sigma_{j'}<36/(30k)$ for **every** $j'$, because the slot, not the ruler, sets the period. (Lemma 1's count still gives such rulers with $c=150+c_0$ if one wants them.)

**Prop. 1 (no $\Delta=0$ event) [proved on paper].** In layout B, for every wheel pair of pool $j$ and every $j'\ne j$: $\delta\notin\mathrm{diff}(D_{j'})$. Same-position pairs have $H_j(\delta)=0$ and no cross-pool ww four-set.

*Proof.* A two-position pair has $\delta\ge\sigma_j-S_j>S\ge\max\mathrm{diff}(D_{j'})$. A same-position pair has $\delta\in\mathrm{diff}(D_j)$, disjoint from $\mathrm{diff}(D_{j'})$ by Lemma 1. In the second case, $0<\delta\le S$ and $|e'|\le\sigma_{j'}/2$ give $|\delta-e'|<\sigma_{j'}$, so $\Delta_{j'}=0$. Lemma 3's count with $\Delta'=0$ is the number of pairs inside one wheel of $j'$ at difference $\delta$, which is 0 by disjointness. $\square$

So DENSITY4_TAIL's "tiny $\theta$" class (same-position pairs at load $T-1$) gets no cross-pool ww load in layout B. In layout A the $\Delta=0$ event occurs: the log's `gap0` counts realisable $(\delta,j')$ hits, 8 at $k=2$ and 613 at $k=32$ [exact computation].

**Prop. 2 ($m=6$ pools) [proved on paper].** In layout B, $h_6(\delta)\le\lfloor\ln(\sigma_{\max}P)/\ln\sigma_{\min}\rfloor$ for every realisable $\delta$.

*Proof.* $e_{j'}=0$ means $\sigma_{j'}\mid\delta$. The counted $\sigma_{j'}$ are distinct primes, so their product divides $\delta$, and $0<\delta\le\sigma_j(P-1)+S<\sigma_{\max}P$. So $\sigma_{\min}^{h_6}<\sigma_{\max}P$. $\square$

**Remark (large $P$).** Prop. 2 is sharp in kind: if $P-1\ge d/\sigma_{\min}$ with $d=\prod_{i=1}^k\sigma_i$, then for $j$ with $\sigma_j=\sigma_{\min}$, $\Delta=d/\sigma_j\le P-1$ and $e=0$ give $\delta=d$, and every $j'\ne j$ has $e_{j'}=0$ and $\Delta_{j'}=d/\sigma_{j'}\ge1$, so $h_6=k-1$ and $H=6(k-1)$. So no $k$-free $\max H$ holds for all $P$; the open question below is for $P\le\sigma_{\min}^{t}$ with $t$ fixed (then $h_6\le t+1$ by Prop. 2, since $\sigma_{\max}<\sigma_{\min}^2$).

Since $\sigma_{\min}>2S\ge30k$, the bound of Prop. 2 *decreases* in $k$ at fixed $P$. In layout A there is no such bound, since slots $2S_j+1$ share factors. The log asserts Prop. 2 in every B row; the realised $\max h_6$ is 2 for $k\ge8$ (3 at $k=4,6$, $P=204800$). In A it is 1–5, growing with $k$ and $P$.

**Prop. 3 (average) [proved on paper].** In layout B, for every pool $j$, every $e\in E_j$ and any $P$,
$$\frac1{P-1}\sum_{\Delta=1}^{P-1}H_j(\sigma_j\Delta+e)\ \le\ \sum_{j'\ne j}36\Bigl(\frac1{\sigma_{j'}}+\frac1{P-1}\Bigr)\ <\ \frac{36(k-1)}{2S+1}+\frac{36(k-1)}{P-1}\ <\ 1.2+\frac{36k}{P-1}.$$

*Proof.* $\sigma_j$ is invertible mod $\sigma_{j'}$ (distinct primes). So as $\Delta$ runs over $\sigma_{j'}$ consecutive integers, $\sigma_j\Delta+e$ runs over every residue mod $\sigma_{j'}$ once, and pool $j'$ contributes at most $\sum_{r\in E_{j'}}m_{j'}(r)=36$ per period (the restriction $\Delta_{j'}\ge1$ only removes terms). $[1,P-1]$ is covered by $\lceil(P-1)/\sigma_{j'}\rceil$ periods. Finally, $2S+1\ge30k+1$. $\square$

So the bound is a $k$-free constant only when $k/(P-1)$ is bounded. For layout A, DENSITY4_PROOF Part 2 ("Average") gives an $O(\log k)$ average over a **full period** of unrestricted differences; that does not by itself give $\Theta(\log k)$ on each finite progression $\Delta\in[1,P-1]$, and no such claim is made here. The computed layout-A means below grow with $k$ [exact computation]. The log's column `sum36/sig` is $\sum_j36/\sigma_j$, and `meanH` is the realised mean over all $(j,\Delta,e)$.

| $k$ | 2 | 3 | 4 | 6 | 8 | 12 | 16 | 24 | 32 |
|---|---|---|---|---|---|---|---|---|---|
| mean $H$, A | 0.561 | 0.848 | 1.045 | 1.304 | 1.476 | 1.697 | 1.845 | 2.055 | 2.211 |
| mean $H$, B | 0.240 | 0.296 | 0.346 | 0.394 | 0.384 | 0.372 | 0.373 | 0.386 | 0.396 |
| max $H$, A ($P=4608$ / $204800$) | 6 / 6 | 12 / 12 | 13 / 18 | 18 / 24 | 19 / 24 | 19 / 24 | 20 / 26 | 22 / 33 | 26 / 33 |
| max $H$, B ($P=4608$ / $204800$) | 6 / 6 | 12 / 12 | 12 / 18 | 13 / 18 | 13 / 14 | 14 / 15 | 13 / 15 | 15 / 15 | 13 / 15 |
| frac. $h_6>0$, A | 1.6% | 2.4% | 2.9% | 3.5% | 4.0% | 4.6% | 5.0% | 5.5% | 6.0% |
| frac. $h_6>0$, B | 0.67% | 0.82% | 0.96% | 1.09% | 1.06% | 1.03% | 1.03% | 1.06% | 1.09% |

[exact computation, density4_hfree.log; means are at $P=4608$ and change only in the 4th digit across $P$.] The log also gives, per row, $\#\{H\ge t\}$ for $t\in\{1,2,3,4,6,7,8,12\}$, $\#\{c\ge t\}$ for $t\le5$, $\max c$ (at most 10, at $k=32$, in both layouts), and the argmax $(j,e,\Delta,\delta)$.

## 2. How many $\delta$ are bad

**Prop. 4 (CRT count) [proved on paper].** In layout B, for fixed $j$, $e\in E_j$ and $t\ge1$,
$$\#\{1\le\Delta\le P-1:\ c_j(\sigma_j\Delta+e)\ge t\}\ \le\ \binom{k-1}{t}31^t\Bigl(\frac{P}{\sigma_{\min}^{t}}+1\Bigr),$$
so the fraction of such $\Delta$ among the $P-1$ values is at most $\frac P{P-1}\bigl[\bigl(\frac{31e}{30t}\bigr)^t+\binom{k-1}t31^t/P\bigr]$.

*Proof.* Choose the $t$ pools $J$ and residues $r_{j'}\in E_{j'}$ ($31^t$ choices). By CRT the conditions $\sigma_j\Delta+e\equiv r_{j'}\pmod{\sigma_{j'}}$ put $\Delta$ in one class mod $\prod_J\sigma_{j'}\ge\sigma_{\min}^t$. For the fraction use $\binom{k-1}t\le(ek/t)^t$ and $\sigma_{\min}>30k$. $\square$

The first term is $k$-free and superexponentially small in $t$. The second term is negligible only while $P\gg\binom{k-1}t31^t$, i.e. for $t\le t^*(P,k)\approx\ln P/\ln(31ek)$. **[open]** A $k$-free tail beyond $t^*$, or a $k$-free bound on $\max c$ (the CRT "$+1$" allows one solution per class, and nothing here excludes it).

## 3. The union bound needs only the histogram

**Prop. 5 [proved on paper, under DENSITY4_TAIL's independence model].** Let $b(h_1,h_6)$ be any bound on $\Pr[L'(\pi)\ge\theta]$ given $(h_1,h_6)$ of $\pi$, such as DENSITY4_TAIL Lemma 3 or the optimised MGF ($\log b$ = `density4_hdist.log_b`, imported unchanged). Then
$$\Pr[\exists\pi:\ L'(\pi)\ge\theta]\ \le\ \sum_j\Bigl[\bar\mu\sum_{\Delta\ge1,\ e\in E_j}m_j(e)\,b\bigl(h(\sigma_j\Delta+e)\bigr)\ +\ w\sum_{e>0}b\bigl(h(e)\bigr)\Bigr],\qquad\bar\mu=\frac{w(w-1)}P.$$

*Proof.* For $\Delta\ge1$, the wheel pairs of pool $j$ with difference $\sigma_j\Delta+e$ are $(p,d),(p+\Delta,d')$ with $d'-d=e$. There are $m_j(e)$ label pairs (Sidon with doubles), so $m_j(e)N_j(\Delta)$ pairs, and $\mathbb EN_j(\Delta)\le\bar\mu$ (DENSITY4_PROOF Lemma 5). Same-position pairs number $w$ per $e>0$. DENSITY4_TAIL Lemma 3 is conditional on $\mathrm{pos}_j$ and depends on $\pi$ only through $(h_1,h_6)$. Sum over pairs and take the expectation over $\mathrm{pos}_j$. $\square$

So bounding the **number** of bad $\delta$, weighted by $m_j(e)$, is exactly what Theorem 3 needs: each realisable $(\Delta,e)$ enters with weight $m_j(e)\bar\mu$, about $36w^2$ per pool in total. In layout B the second sum is 0 (Prop. 1).

**[exact computation at $P_{\rm row}$; extrapolation elsewhere]** The log evaluates this sum with the row's $(\Delta,e)$-density held fixed. That is exact at the row's own $P$; at any other $P$ it uses another $P$'s histogram, the same "fixed distribution" reading as DENSITY4_HDIST's $P_{\rm sum}$, and is an **extrapolation**, not a computation. It uses $\theta=T/2$, $w=T-3$, $b=\min(1,\text{Markov},\text{optimised MGF})$, and reports the least $P$ with sum $\le\frac12$, next to DENSITY4_TAIL's worst case ($H=6(k-1)$). In $P/T$, from the histogram at $P_{\rm row}=204800$ (so each threshold $P$ that differs from 204800 is an extrapolation):

| $k$ | $T=36$: A / B / worst | $T=64$: A / B / worst | $T=100$: A / B / worst |
|---|---|---|---|
| 2 | 4717 / 2672 / 48,690 | 846 / 612 / 3163 | 319 / 258 / 762 |
| 8 | 23,420 / 9257 / 858,800 | 2151 / 1249 / 37,240 | 616 / 418 / 7439 |
| 32 | 93,280 / 23,830 / 9,584,000 | 4991 / 2134 / 277,300 | 1169 / 593 / 45,950 |

(The other $P_{\rm row}\in\{4608,9216,65536\}$ give the same entries to within 1.2% for $k\le8$ and up to 4.6% at $k=32$: the largest spread is $k=32$, $T=36$, B, which is 22,780 from the $P_{\rm row}=4608$ histogram and 23,830 from 204800.) **[heuristic] Reading.** Layout B saves 1.2–4× over A and 3–400× over the worst case. What is left of B's growth in $k$ (258 → 593 at $T=100$) is about the size of the union bound's pair-count factor $(36kw^2)^{12/\theta}$, which gives $16^{12/50}\approx1.9$ against the observed $2.3$. It does not come from $H$, whose mean and max are flat in $k$ from $k=8$ on. Comparison with the $P/T$ that DENSITY4_RANDOM's search chose ([density4_random.log](density4_random.log), $k=2$: 128 at $T=36$, 1024 at $T=64$, 512 at $T=100$; $k=8$, $T=36$: 256): at $T=36$ the union-bound thresholds are far above the searched values ($k=2$: 4717 / 2672 vs 128; $k=8$: 23,420 / 9257 vs 256). At $k=2$ and $T\ge64$ they are **below** them: A / B $=846/612$ vs 1024 at $T=64$, and $319/258$ vs 512 at $T=100$. The two are different quantities (the search's $P$ is the first $P$ in its doubling sequence with no wrong initial load in one seeded instance, and also covers wr, rr and within-pool loads, which this sum does not), so no ordering between them is claimed.

## 4. The $P$ that Theorem 3 gives with this $H$ (formula only)

With $H^*=\max_{\pi}H(\pi)$ over the realisable wheel pairs of layout B, DENSITY4_TAIL Theorem 3 holds with $H=H^*$ in place of $6(k-1)$:
$$P\ \ge\ \min\Bigl\{36kw^2\cdot\frac{w(w-1)H^*}{\theta},\ \frac{e\,w(w-1)H^*}{\theta}(36kw^2)^{12/\theta}\Bigr\},$$
and for $T\ge24\ln(36kw^2)$, $\theta=T/2$, this is $P\ge2e^2H^*T$.

- **Proved:** $H^*\le c^*+5h_6^*$, with $h_6^*\le\lfloor\ln(\sigma_{\max}P)/\ln\sigma_{\min}\rfloor$ (Prop. 2) and $c^*\le k-1$. So the proved worst case is still $O(kT)$, but with the $m=6$ part reduced from $6(k-1)$ to $O(1+\log P/\log k)$ (the floor in Prop. 2 is at least 1 at every $P$, so the additive constant stays).
- **[exact computation]** $H^*\le18$ for the nine computed $k\in\{2,3,4,6,8,12,16,24,32\}$ and $P\in\{4608,9216,65536,204800\}$ only, giving $P\ge2e^2\cdot18\,T\approx266T$ at large $T$ in that range, against $88.7(k-1)T$ (up to $2750T$ at $k=32$) in the worst case.
- **[open]** Whether $H^*$ stays bounded as $k\to\infty$ for $P\le\sigma_{\min}^t$, $t$ fixed (for $P>\prod\sigma_i/\sigma_{\min}$ it equals $6(k-1)$, Remark after Prop. 2; the data are flat from 8 to 32, but rise with $P$ at $k\le6$); a proof would need Prop. 4 beyond $t^*$. Prop. 5 shows that a tail bound on the histogram is enough, so a bound on $\max_\delta H$ is not needed. The $\Delta=0$, wr, rr and within-pool loads are untouched, and so is $P=O(T)$.

## Claims

- [proved on paper] Props 1–5 (Prop. 5 under DENSITY4_TAIL's independence model).
- [exact computation] Every number in the tables and in the log: the $H$, $c$, $h_6$ histograms over **every** realisable $(\Delta,e)$ of every pool, both layouts, $k\in\{2,3,4,6,8,12,16,24,32\}$, $P\in\{4608,9216,65536,204800\}$; the maximum-slot ratio for $k\le200$; the union sum at each row's own $P$.
- [extrapolation] Union-sum $P/T$ thresholds at a $P$ other than the row's (fixed-histogram reading).
- [heuristic] The slot ratio beyond $k=200$; host ratio $\approx$ slot ratio at equal positions; the reading of the $P/T$ table.
- [open] A proved $k$-free $\max H$ for $P\le\sigma_{\min}^t$ ($t$ fixed), or a histogram tail beyond $t^*$; $P=O(T)$.

## Reproducing

`python3 -IB density4_hfree.py > density4_hfree.log` (assertions on; it imports `density4_rulers` and `density4_hdist`, and through the latter `density4_random`, so run it inside the repository). The script computes $H$ for every $(j,e,\Delta)$ by enumerating, for each other pool $j'$ and residue $r\in E_{j'}$, the progression of $\Delta$ solving $\sigma_j\Delta+e\equiv r\pmod{\sigma_{j'}}$. Per row it re-checks 200 seeded random entries and the argmax against an independent per-$\delta$ decomposition. It asserts Lemma 1's window $15k\le S_k\le150k-34$, the rulers' Sidon-with-doubles property and disjoint differences (`density4_rulers.check`), $\sigma_j>2S$ prime and distinct, Prop. 2, and `gap0 = 0` in layout B. Per-row times go to stderr. **Runtime:** 13 min 20 s wall on one core (`total 799.9s` of compute, on a loaded machine), peak RSS 4.8 GB, mostly in the $k\ge24$, $P=204800$ rows. Log sha256 `a28dd6a2…`. To check a subset quickly, edit `KS`/`PS` at the top: $k\le8$, $P\le9216$ takes about 5 s.
