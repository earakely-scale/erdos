# DENSITY4_PROOF: rulers and cross-pool load (Erdős #530, BOUND part P6d)

This note works on the last [open] item of [DENSITY4_RANDOM](DENSITY4_RANDOM.md): "a proof that $P=O(T)$ and $S=O(k)$ suffice for all $k$". It does **not** close P6, and it does not prove $P=O(T)$ or $t=\Theta((MV)^{1/3})$ for that layout.

- **Part 1, [proved on paper]:** for every $k$ there are $k$ disjoint-difference six-site rulers in $[0,S]$ with $15k\le S\le150k-34$. **[exact computation]** The greedy procedure from the proof gives $\max_{k\le200}S_k/k=658/15\approx43.87$.
- **Part 2, [proved on paper]:** an exact formula for the cross-pool load on a wheel pair, and a bound on its expectation, one pool at a time. **The bound summed over pools is not $k$-free.** For a fixed wheel pair, the number of pools that can contribute is only bounded by $k-1$. Averaged over differences it is $O(\log k)$ in this layout, because the pool rulers have different lengths $S_j$, and that average is tight. So the heuristic "$18w^2/(cP)$, independent of $k$" in DENSITY4_RANDOM needs every $S_j=\Theta(k)$, which the layout does not guarantee. No union-bound value of $P$ is derived (criterion 5: partial).
- **Part 3:** what a within-pool argument would need.

Notation is DENSITY4_RANDOM's. Pool $j$ has ruler $D_j=\{0=d_0<\dots<d_5=S_j\}$, slot $\sigma_j=2S_j+1$ and wheel positions $\mathrm{pos}_j\subseteq\{0,\dots,P-1\}$ with $|\mathrm{pos}_j|=w$. Its wheel sites are $\omega_j+\sigma_jp+d$ ($p\in\mathrm{pos}_j$, $d\in D_j$). Its record region is $20(h+1)$ sites in $[0,\rho_j]$ (10 marks and $10h$ helper pairs), and $\omega_j\ge2\rho_j+1$ (`make_pool`: $\omega=\max(W,\rho)+\rho+1$). All of this is shifted by $1+Ra_j$, which does not change any difference inside a pool.

## Part 1: $S=O(k)$

"Sidon with doubles" (the script's test: the 21 sums $a+b$, $a\le b$, are distinct) is equivalent to *the 15 positive differences are distinct*. If $a+b=c+d$ with $\{a,b\}\ne\{c,d\}$, then $a-c=d-b\neq0$ gives two different pairs with the same difference, and conversely.

**Lemma 1 [proved on paper].** Build rulers $D_1,D_2,\dots$ in turn. Start each one at $\{0\}$ and add five sites, each the smallest integer $e\ge1$ that keeps (i) the ruler's differences distinct and (ii) them disjoint from the $15(j-1)$ differences of earlier rulers. Then ruler $j$ lies in $[0,150j-34]$. Hence $S_k=\max_{j\le k}\max D_j\le150k-34$, so $c=150$ works. Also $S_k\ge15k$.

*Proof.* Suppose the partial ruler $X$ has $i\le5$ sites and own differences $O$ ($|O|=\binom i2$), and let $U$ be the earlier differences ($|U|=15(j-1)$). A candidate $e\ge1$ is bad only if

- $e\in X$: at most $i$ values;
- $|e-x|=|e-y|$ for some $x\ne y$ in $X$, i.e. $e=(x+y)/2$: at most $\binom i2$ values;
- $|e-x|\in U\cup O$ for some $x\in X$, i.e. $e=x\pm u$: at most $2i\bigl(15(j-1)+\binom i2\bigr)$ values.

Otherwise the $i$ new differences $|e-x|$ are distinct from each other and from $U\cup O$, as required. The count increases with $i$. At $i=5$ it is $5+10+10(15j-5)=150j-35$, so some $e\in[1,150j-34]$ is good, and the smallest good $e$ is at most that. Every site of ruler $j$ is such an $e$. For the lower bound: the $15k$ differences are distinct positive integers $\le S_k$. $\square$

The same counting gives more: sort the per-ruler maxima as $D_{(1)}\le\dots\le D_{(k)}$. The $i$ shortest rulers have $15i$ distinct differences $\le D_{(i)}$, so $D_{(i)}\ge15i$ (used in Part 2).

**[exact computation]** [density4_rulers.py](density4_rulers.py) runs exactly this greedy for $k=1..200$ (one run; ruler $k$ extends the run for $k-1$). It asserts Lemma 1's bounds, the Sidon-with-doubles property of every ruler and the pairwise disjointness of all $15k$ differences. It logs every ruler, $S_k$ and $S_k/k$ to [density4_rulers.log](density4_rulers.log):

- $\max_{k\le200}S_k/k=658/15\approx43.87$, and $S_{200}/200=43.345$. This is consistent with $c=150$; the greedy's true constant looks like about 44.
- The per-ruler maxima grow linearly: ruler $k$ ends near $43k$, and $\min_iD_{(i)}/(15i)=1.333$.
- $\sum_j1/(2D_j^{\max}+1)=0.0838$ at $k=200$, a harmonic sum.

**Runtime:** 7.1 s wall on one core, 13 MB. Two runs gave byte-identical output (sha256 `e3b06283…`).

**The script's own draw.** DENSITY4_RANDOM's `draw_labels` (uniform draws, $S$ starting at 31 and growing by 8 per 20000 failures) is not rerun here: in a test, rulers $1..10$ with one seed had not finished after 100 s. Lemma 1 is about the greedy, not that draw. The DENSITY4_RANDOM table ($S/k\approx26$–$49$ at $k\le8$) is in the same range as the greedy's ($20$ at $k=1$, then $36.5$–$43.9$). That the random draw keeps $S=O(k)$ is [heuristic].

## Part 2: cross-pool load on a wheel pair

Fix pool $j$ and a wheel pair $\pi=\{u<v\}$ of it, with $\delta=v-u$. Either $\pi$ lies in one wheel ($\delta\in\mathrm{diff}(D_j)$, so $\delta\le S_j$), or it lies in two wheels at positions $p<p'$, with $\delta=\sigma_j(p'-p)+(d'-d)\ge S_j+1$.

**Lemma 2 (exact load) [proved on paper].** The number of cross-pool additive four-sets containing $\pi$ is
$$\mathrm{cross}(\pi)=\sum_{j'\ne j}r_{j'}(\delta),$$
where $r_{j'}(\delta)$ is the number of pairs $\{x<y\}$ of sites of pool $j'$ with $y-x=\delta$.

*Proof.* By DENSITY3 Lemma 1, a cross-pool four-set has two sites in each of two pools, $\{x_1,x_3\}$ in one and $\{x_2,x_4\}$ in the other, with $x_1-x_3=x_4-x_2$. Its four other pairs join different pools. So a pair inside pool $j$ lies in such a four-set only as one of its two within-pool pairs, and the other within-pool pair is a pair of pool $j'\ne j$ with the same difference. Each such pair $\{x,y\}$ gives exactly one four-set $\{u,v,x,y\}$ ($u+y=v+x$), and different pairs give different four-sets. $\square$

Split $r_{j'}(\delta)=\mathrm{ww}+\mathrm{wr}+\mathrm{rr}$ by the kinds of the two sites (wheel–wheel, wheel–region, region–region).

**Lemma 3 (wheel–wheel term, exact) [proved on paper].** Write $\delta=\sigma_{j'}\Delta+e$ with $|e|\le S_{j'}$. This is unique, since $\sigma_{j'}=2S_{j'}+1$. Then
$$\mathrm{ww}_{j'}(\delta)=m_{j'}(e)\,N_{j'}(\Delta),$$

- with $m_{j'}(0)=6$, $m_{j'}(e)=1$ if $|e|\in\mathrm{diff}(D_{j'})$, and $m_{j'}(e)=0$ otherwise;
- with $N_{j'}(\Delta)=\#\{p\in\mathrm{pos}_{j'}:p+\Delta\in\mathrm{pos}_{j'}\}$ for $\Delta\ge1$, and $N_{j'}(0)=w$. The case $\Delta=0$ needs $e=\delta>0$.

*Proof.* Two wheel sites $(p,d)$, $(p'',d'')$ of pool $j'$ with $p''\ge p$ differ by $\sigma_{j'}(p''-p)+(d''-d)$ with $|d''-d|\le S_{j'}$. By uniqueness this equals $\delta$ iff $p''-p=\Delta$ and $d''-d=e$. By Sidon-with-doubles, $d''-d=e\ne0$ has exactly one ordered solution if $|e|\in\mathrm{diff}(D_{j'})$ and none otherwise; $e=0$ has six ($d=d''$). For $\Delta=0$ only $e>0$ counts (one ordered pair inside each of the $w$ wheels). $\square$

**The $\Delta=0$ case.** If $\pi$ lies in one wheel, $\delta\in\mathrm{diff}(D_j)$, which is disjoint from $\mathrm{diff}(D_{j'})$, so this case never happens. If $\pi$ spans two wheels, $\delta\ge S_j+1$, and $\delta\in\mathrm{diff}(D_{j'})$ is possible only when $S_{j'}>S_j$. Then pool $j'$ contributes **exactly $w=T-h$** pairs on its own. Nothing in the layout rules this out; it needs a position gap $p'-p$ in pool $j$ with $\sigma_j(p'-p)+(d'-d)\in\mathrm{diff}(D_{j'})$, i.e. $p'-p\le S_{j'}/\sigma_j$. The measured cross loads ($\le4$) show it did not happen in the logged rows. In general it must be excluded as a separate event (see "What is missing").

**Lemma 4 (other terms) [proved on paper].** Let $n_R=20(h+1)$ be the number of region sites per pool.

- $\mathrm{rr}_{j'}(\delta)\le n_R-1$, and $\mathrm{rr}_{j'}(\delta)=0$ if $\delta>\rho_{j'}$.
- $\mathrm{wr}_{j'}(\delta)=0$ if $\delta\le\rho_{j'}$. In general $\mathrm{wr}_{j'}(\delta)\le\#\{(r,d):\omega_{j'}+\sigma_{j'}p+d-r=\delta\text{ for some }p\in\mathrm{pos}_{j'}\}$, which is at most $6n_R$.

*Proof.* Each site has at most one partner at distance $+\delta$, which gives the bound on rr. Region sites lie in $[0,\rho]$, so region pairs differ by at most $\rho$. Wheel sites are $\ge\omega\ge2\rho+1$, so a wheel–region difference is $\ge\rho+1$. Given $(r,d)$, the equation fixes $p$. $\square$

**Lemma 5 (expectation, one pool) [proved on paper for ww].** Model $\mathrm{pos}_{j'}$ as a uniform $w$-subset of $\{0..P-1\}$, independent of $\pi$, of all rulers and regions, and of $\mathrm{pos}_{j''}$ for $j''\neq j'$. (The script draws everything from one seeded stream, so this independence is a modelling assumption, not a fact about the seeded run.) Then for $\Delta\ge1$,
$$\mathbb E\,\mathrm{ww}_{j'}(\delta)=m_{j'}(e)\,\frac{(P-\Delta)\,w(w-1)}{P(P-1)}\le m_{j'}(e)\,\frac{w(w-1)}{P}.$$

*Proof.* Each of the $P-\Delta$ pairs $(p,p+\Delta)$ lies in $\mathrm{pos}_{j'}$ with probability $\frac{w(w-1)}{P(P-1)}$. $\square$

**[heuristic]** $\mathbb E\,\mathrm{wr}_{j'}(\delta)\lesssim6n_Rw/P$, since each $(r,d)$ fixes one position $p$. This is not proved, because $\omega_{j'}=\max(W_{j'},\rho_{j'})+\rho_{j'}+1$ depends on $\max\mathrm{pos}_{j'}$ through $W_{j'}$. So the position that $(r,d)$ needs is not independent of $\mathrm{pos}_{j'}$.

**Summing over pools: where $k$ enters [proved on paper].** By Lemmas 2–5, the wheel–wheel part satisfies
$$\mathbb E\sum_{j'\ne j}\mathrm{ww}_{j'}(\delta)\le\frac{w(w-1)}{P}\,H_j(\delta)+w\,\#\{j':\delta\in\mathrm{diff}(D_{j'})\},\qquad H_j(\delta)=\sum_{j'\ne j}m_{j'}(e_{j'}(\delta)).$$
The factor $H_j(\delta)$ is the whole question.

- *Worst case.* The only general bound is $H_j(\delta)\le6(k-1)$. It is attained when $\delta$ is a common multiple of all $\sigma_{j'}$, which is possible once $\sigma_jP$ exceeds that multiple. For a *fixed* wheel pair, then, there is no $k$-free bound from this argument.
- *Average.* Over $\delta$ running through a full period of $\sigma_{j'}$, $m_{j'}(e)$ averages $\frac{6+30}{2S_{j'}+1}$, since $e=0$ has weight 6 and the 30 values $\pm\mathrm{diff}(D_{j'})$ weight 1. With $D_{(i)}\ge15i$ (Part 1),
$$\overline{H}\le\sum_{i=1}^{k}\frac{36}{30i+1}\le\frac{6}{5}(1+\ln k).$$
  This is **tight up to the constant** for rulers whose maxima grow linearly, as both the greedy (log: ruler $k$ ends near $43k$, $\sum1/(2D_j+1)=0.0838$ at $k=200$) and the script's draw (each pool restarts at $S=31$, so early pools are short) do. So even on average the layout has a $\ln k$ factor. DENSITY4_RANDOM's heuristic $18w^2(k-1)/(SP)$ replaced every $S_{j'}$ by the largest $S$.
- *A $k$-free average needs* every ruler to have $S_{j'}\ge c_0k$. One way is to take all rulers inside $[c_0k,ck]$ apart from 0. Lemma 1's counting still works there with $c=150+c_0$, so this is a cheap change to the layout, but it is **not** what the script does and is not tested here. Even then the worst case over $\delta$ stays $6(k-1)$ unless the slots are chosen so that no $\delta\le\sigma_jP$ is a common multiple of many of them.

**Comparison with the log [exact computation, from density4_random.log].** The measured cross-pool loads are $\le4$ at $k\le8$. In those rows $w^2/P$ runs from $0.046$ ($L=10$, $k=4$) to $0.74$ ($L=10$, $k=1$, where there is no other pool). At $k\le8$ the worst-case factor is $H\le42$, and $\ln k\le2.1$. None of the bounds above is contradicted by loads $\le4$. The data cannot separate $O(1)$ from $O(\log k)$ at $k\le8$.

**What is missing for criterion 3's target [open].**

1. A $k$-free bound on $H_j(\delta)$ for every wheel-pair difference, or a layout change that gives one (common long rulers, plus slots with no common multiple below $\sigma P$). [DENSITY4_HFREE](DENSITY4_HFREE.md) takes distinct prime slots above $2S$: this removes the $\Delta=0$ event, gives $h_6\le\ln(\sigma_{\max}P)/\ln\sigma_{\min}$ and an average $H<1.2+36k/(P-1)$ (proved; a constant only for bounded $k/P$), and $\max H\le18$ for the nine computed $k\in\{2,\dots,32\}$ and $P\le204800$ (exact computation).
2. A proof for the wr expectation (the $\omega$–$\max\mathrm{pos}$ dependence above), and a bound on $\sum_{j'}\mathrm{rr}_{j'}(\delta)$ better than $(n_R-1)\#\{j':\rho_{j'}\ge\delta\}$, which also grows with $k$. [DENSITY4_WR](DENSITY4_WR.md) makes $\omega$ position-independent, proves $\mathbb E\,\mathrm{wr}_{j'}(\delta)=\frac wPC(\delta)\le6n_Rw/P$ with a Chernoff tail, and an exact rr formula with the $k$-free per-pool bound $\max(20,2(h+1))$; the sums over pools stay open in the worst case.
3. A tail bound for $\sum_{j'}\mathrm{ww}_{j'}$. The union bound runs over about $18kw^2$ wheel pairs, so expectations alone (Markov) need $P\gtrsim k w^4H/T$, which is useless. One needs concentration of $N_{j'}(\Delta)$ for a uniform $w$-subset, e.g. via negative association of the indicators. That plus item 1 would give a $P$ in terms of $T,w$. [DENSITY4_TAIL](DENSITY4_TAIL.md) proves such a tail bound ($N(\Delta)$ is Chernoff-dominated by twice a Poisson($\mu/2$) variable) and the union-bound $P$ it gives, $O(kT)$ for fixed $k$ under the worst-case $H$.
4. Excluding the $\Delta=0$ event ($\delta\in\mathrm{diff}(D_{j'})$, load $w$ at once). It needs a short position gap in pool $j$, so it should be rare at large $P$ [heuristic]. Or it can be made impossible by forcing $S_{j'}<\min_j\sigma_j$, e.g. by the common-length rulers of item 1. [DENSITY4_GAP0](DENSITY4_GAP0.md) gives the exact probability: it is not rare at $P=O(T)$, the condition above only gives $G_{j,j'}\le1$, and a common slot $2S_{\max}+1$ makes the event impossible.

So no value of $P$ is claimed here.

## Part 3: the within-pool wheel load

DENSITY4_RANDOM's log shows that the class rejecting small $P$ is *wheel pairs at one position*, at initial load exactly $T-1$. A same-position pair has difference $d'-d\in\mathrm{diff}(D_j)$. By the argument of Lemma 3 applied inside pool $j$, the other wheel–wheel pairs of pool $j$ at that difference are exactly the copies of the same label pair in the other $w-1$ wheels: one per wheel, independent of $P$ and of the positions. Its cross-pool wheel–wheel term has no $\Delta=0$ part, by disjoint differences; the other cross terms are those of Part 2. What is left is the within-pool four-sets of other shapes (3-AP-type sets, and pairs with a wheel site and a region site), and those do depend on the positions and on $\omega_j$. An argument that $P=O(T)$ suffices would have to:

- (a) list the within-pool four-set shapes through a same-position pair and count each exactly, as Lemma 3 does for the cross-pool ww term. This would show which of them can push the load from its $P$-independent part up to $T$, and by how much at a given $P$;
- (b) do the same for two-position wheel pairs (measured $\le25$) and wheel–region pairs ($\le12$), and give a tail bound for the position-dependent counts. This needs the same concentration tool as item 3 above, now for 3-AP and gap counts of a uniform $w$-subset of $\{0..P-1\}$. [DENSITY4_TWOPOS](DENSITY4_TWOPOS.md) does (b) for two-position wheel pairs: an exact within-pool load formula, NA tail bounds, and a union bound that, for one pool, is $k$-free and makes that pool's class clean with probability $\ge\frac12$ at $P\ge36T$, $T\ge1000$; for all $k$ pools simultaneously (within-pool loads only) the same holds for $T\ge1000+58\ln k$. Both statements cover that class alone. [DENSITY4_WRIN](DENSITY4_WRIN.md) does (b) for wheel–region pairs: load $F+Y$ with $F\le1$ fixed and $Y$ a weighted position count, an NA tail bound, and a union bound over all $k$ pools that is $k$-free up to $\log k$ and, with room $\theta=T/2$, holds for every $P\ge w$ once $T\ge8e(n_R-1)$ and $24\log_2(24kTn_R)\le T$ (Corollary 4); for $h=3$ ($n_R=80$) the first condition is $T\ge1718$, e.g. every $k\le2^{40}$ at $T\ge1718$.

**[heuristic]** That the load is exactly $T-1$ at every accepted row suggests the binding class is mostly fixed by the design and not by $P$. Then the large $P/T=128$–$512$ the search needed would come from the rarer position-dependent shapes, together with the factor-2 grid and draw noise that DENSITY4_RANDOM already points to at $L=10$. This is not checked here. Nothing here claims $P=O(T)$.

## Reproducing

`python3 density4_rulers.py > density4_rulers.log` (assertions must be on), 7 s. No existing script or log changes.
