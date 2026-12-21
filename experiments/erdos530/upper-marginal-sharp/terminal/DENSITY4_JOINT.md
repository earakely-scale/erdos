# Erdős #530, P6χ. Joint initial loads of pairs meeting a wheel

**[exact computation]** On the seven original WRIN hosts, every within-pool wheel–region pair has load below $T$. The largest fraction is $12/36$. The two-wheel pairs at one position account for every threshold violation among the pairs meeting a wheel. Section 1 gives the loads of the maximizing pairs, with their components counted on the same pair.

**[proved on paper]** Sections 2–3 give a sufficient $P$ for probability at most $1/2$ that **any within-pool wheel–region pair** has total initial load at least $T$. This includes all three kinds of foreign partner, even when the wheel translation depends on the largest sampled position. Section 4 gives a finite test of the fixed rulers and regions that is necessary and sufficient for some $P$ to work for **all pairs meeting a wheel**, including pairs with sites in different pools. A two-pool example fails the test and has a wheel pair of load at least $52$ at $T=36$ for every draw.

The ambient question concerns Sidon subsets of finite sets. The offline references include the upper bound of Phal–Gemini (Formal Conjectures PR 8984), the compression lower bound of Bailleul–Riblet (arXiv:2605.03181), the October 2026 sidon-palomar report (the earliest supplied proof of the coefficient $2/(3\sqrt3)$), and Park's subsequent proof (Zenodo 10.5281/zenodo.24528338). The results here concern the initial load test in the swarm's terminal-graph construction. Literature checking was confined to the offline collection.

## 1. Seven original hosts [exact computation]

Fix $h=3$, $T=L^2$, $w=T-3$ and $n=20(h+1)=80$. Pool $j$ has $n$ region sites, a six-label ruler $D_j\subset[0,S_j]$, slot $\sigma_j=2S_j+1$, and a set of $w$ positions $X_j\subset[0,P)$. Each wheel row consists of the six sites $\omega_j+\sigma_jp+d$ for fixed $p\in X_j$ and all $d\in D_j$, in pool-local coordinates. The region lies in $[0,\rho_j]$. The original translation is $\omega_j=\max(\sigma_j\max X_j+S_j,\rho_j)+\rho_j+1$. Use the original host coordinates, including the pool shifts, to identify pairs in the log.

For a target pair in a single pool, write its split as $(a,b,z,s,v,r)$. The first two counts are within-pool four-sets with four wheel sites or with two wheel and two region sites, respectively. The remaining counts are cross-pool four-sets. Their foreign partner consists of two wheel sites at distinct positions ($z$), two wheel sites in one row ($s$), a wheel and a region site ($v$), or two region sites ($r$). These six classes exhaust the load. A summand called $F+Y$ in WRIN is $b$ for a target with one wheel and one region site. For a target with two wheel sites, $b$ counts region pairs at the target difference. The distinction matters when using the published tail bounds. [WRIN, Proposition 1](DENSITY4_WRIN.md), [TWOPOS, Proposition 1](DENSITY4_TWOPOS.md), [PROOF, Lemma 2](DENSITY4_PROOF.md).

| $L$ | $k$ | drawn $P$ | $T$ | WR | same-row WW | two-row WW | profile $P$, WR |
|---:|---:|---:|---:|---|---|---|---:|
| 6 | 1 | 576 | 36 | 4/36 (0,4,0,0,0,0) | 37/36 (36,1,0,0,0,0) | 30/36 (30,0,0,0,0,0) | 720 |
| 6 | 1 | 4608 | 36 | 3/36 (0,3,0,0,0,0) | 33/36 (32,1,0,0,0,0) | 22/36 (2,20,0,0,0,0) | 720 |
| 6 | 2 | 4608 | 36 | 6/36 (0,0,6,0,0,0) | 35/36 (34,1,0,0,0,0) | 23/36 (23,0,0,0,0,0) | 227824 |
| 6 | 4 | 9216 | 36 | 12/36 (0,0,12,0,0,0) | 35/36 (34,1,0,0,0,0) | 21/36 (1,0,0,0,0,20) | 810213 |
| 8 | 1 | 2048 | 64 | 4/64 (0,4,0,0,0,0) | 67/64 (66,1,0,0,0,0) | 37/64 (37,0,0,0,0,0) | 588 |
| 8 | 2 | 65536 | 64 | 6/64 (0,0,6,0,0,0) | 63/64 (62,1,0,0,0,0) | 17/64 (17,0,0,0,0,0) | 44330 |
| 10 | 1 | 3200 | 100 | 5/100 (0,5,0,0,0,0) | 109/100 (108,1,0,0,0,0) | 55/100 (55,0,0,0,0,0) | 532 |

Each load column gives the maximum as a fraction of $T$ and the maximizing pair's six counts. Ties go to the lexicographically first pair of integer sites. The log gives its coordinates, the count of all target pairs and the count reaching $T$ for each class. For targets whose sites are in different pools, the log gives separate WR and WW maxima and classifies the two *complementary* sites as RR, WR or WW. For a cross-pool target $(x,y)$ its load is $\sum_{g>0}a_x(g)a_y(g)$, where $a_x(g)$ counts partners at absolute distance $g$ within $x$'s pool. Each choice of one partner for each endpoint gives exactly one four-set. The checker compares these counts, component by component, to an independent traversal of the host's four-sets, also checking zero-load pairs.

## 2. The common probability bound [proved on paper]

Fix the non-position data of every ordinary pool. The $X_j$ are independent uniform $w$-subsets. This is the probability model used below. The seven seeded constructions in §1 supply individual samples. The proofs work with the original $\omega$ or WR's position-independent translation. One may give the sampled positions random distinct seat numbers $1,\ldots,w$ by taking a uniformly ordered sample without replacement. Given all other seats in one pool, a remaining seat is uniform on $P-w+1$ possible values. The $N=6kwn$ within-pool WR targets are indexed by pool, seat, label and region site. A union bound over these indices requires no independence between targets.

For a WR target let $\delta=x-r>0$ denote its difference, in local coordinates. The exact identity behind the bound is
$$
\ell=F+Y+Z+V+R,\qquad
Z=z,\quad V=v,\quad R=s+r_{\rm foreign}.
\tag{1}
$$
Here $R$ counts foreign same-row WW and RR partners. To see the identity, separation by pool indices forces each cross-pool four-set to have two sites in each of two pools, with the same within-pool difference. Conversely each foreign pair at $\delta$ gives a distinct four-set. Within the target pool, balance between wheel and region sites gives WRIN's $F+Y$, where $F\le1$. Conditional on the target seat being $p$, $Y$ is the sum of weights $c_q$ on a uniform $(w-1)$-subset of the remaining $P-1$ positions. The weights have mass at most $2(n-1)$ and maximum at most two. [PROOF, Lemma 2](DENSITY4_PROOF.md), [WRIN, Proposition 1](DENSITY4_WRIN.md), [CQ, Theorem 1](DENSITY4_CQ.md).

For a uniform $l$-subset of $m$ positions with weights in $[0,b]$, let $\mu$ be its expected weight. The log moment generating function at $\lambda\ge0$ is at most $(\mu/b)(e^{b\lambda}-1)$. Indeed, expand $\prod_q(1+(e^{\lambda c_q}-1)I_q)$. The probability that all $a$ specified distinct positions occur is at most $(l/m)^a$. The product of the single-position expectation bounds therefore suffices. Apply $1+v\le e^v$ and the chord bound $e^{\lambda c}-1\le (c/b)(e^{\lambda b}-1)$. In particular $Y$ has this bound with $b=2$ and $\mu\le 2(n-1)(w-1)/(P-1)$.

**The two random terms in the question.** Given the entire target pool, $\delta$ is fixed. In a foreign pool $i$, write $\delta=\sigma_i\Delta+e$, $|e|\le S_i$. The positive-gap WW term is zero for $\Delta=0$, and for $\Delta\ge1$ it is $m_i(e)N_i(\Delta)$, where $m_i(e)\in\{0,1,6\}$ and $N_i$ counts pairs of sampled positions at gap $\Delta$. The Poisson comparison bounds $\log\mathbb E e^{sN_i}$ by $(w(w-1)/P)(e^s-1)$, including gaps outside the support. The foreign pools are independent given the target pool. Multiplying their conditional bounds, then averaging against $e^{\lambda Y}$ conditional on the target seat $p$, gives
$$
\log\mathbb E[e^{\lambda(Y+Z)}\mid p]
 \le \frac{A_0}{b_0(P-1)}(e^{b_0\lambda}-1),\qquad
 A_0=2(n-1)(w-1)+6(k-1)w(w-1).
\tag{2}
$$
Use $b_0=6$ for $k>1$ and $b_0=2$ for $k=1$. The chord bound permits replacing a smaller weight cap by a larger one. The same conditional first-moment estimate is $A_0/(P-1)$. This conditioning accounts for the dependence of $\delta$ on the target pool. [TAIL, Theorem 3](DENSITY4_TAIL.md), [POISSON_GEN, Poisson comparison and weighted consequence](DENSITY4_POISSON_GEN.md).

**Converting moments to integer thresholds.** Suppose for one target
$$
\mathbb E[1_G U]\le\mu,\qquad
\mathbb E[1_G e^{\lambda U}]\le\exp\bigl[(\mu/b)(e^{b\lambda}-1)\bigr],
\qquad \mu=A/(P-1).
$$
For $t\ge\mu>0$, exponential Markov with $b\lambda=\log(t/\mu)$ gives
$\Pr(G,\ U\ge t)\le(e\mu/t)^{t/b}$, after dropping $e^{-\mu/b}$. Ordinary Markov gives $\mu/t$. Define $Q(A,b,t,d)$ to be a sufficient integer $P\ge w$ obtained by requiring $x=P-1$ to satisfy **either** inequality
$$
tx\ge dNA,\qquad (4tx)^t\ge(11A)^t(dN)^b. \tag{3}
$$
The second uses $e<11/4$ and implies $t>\mu$. Either certifies probability at most $1/d$ for **any** of the $N$ targets to attain $t$ on $G$. The checker uses integer comparisons for these certificates. With $G$ the whole sample space and $t=T-1$, §2 gives $P_{\rm core}=Q(A_0,b_0,T-1,2)$ for $F+Y+Z$. The other two terms in (1) enter next.

## 3. All terms on the same WR pair [proved on paper]

Put $m=\lfloor P/2\rfloor$ and let $G$ be the event that the maximum in each pool is at least $m$. A uniform $w$-subset lies below $m$ with probability $\binom mw/\binom Pw\le 2^{-w}$, so $\Pr(G^c)\le k2^{-w}$. The full random term will be $U=Y+Z+V$.

**Fix one foreign pool and condition on its maximum $a\ge m$.** Its other $w-1$ positions form a uniform subset of $[0,a)$. Its translation $\omega_i(a)$ is now fixed. A WW difference is at most $\sigma_i a+S_i$, whereas every WR difference exceeds that value. Thus at the fixed target difference $\delta$, at most one of the following two cases can contribute.

1. **WW, positive gap.** For $1\le\Delta\le a$, the count before label multiplicity is $N'(\Delta)+I_{a-\Delta}$, where $N'$ counts gaps entirely below $a$ and $I$ tests membership in the smaller sample. The two terms may be dependent. By Cauchy–Schwarz, their exponential moment at $\lambda m_i(e)$ is bounded by the geometric mean of the two moments at $2\lambda m_i(e)$. POISSON_GEN bounds the first log moment by $\frac{(w-1)(w-2)}a(e^{2\lambda m_i(e)}-1)$, and the Bernoulli bound for the second uses $(w-1)/a$ in place of the fraction. The resulting log moment is at most
   $$\frac{6(w-1)^2/a}{12}(e^{12\lambda}-1).$$
   Zero multiplicities and unattainable gaps contribute zero load.
2. **WR.** At position $q$ the weight is the number of $d\in D_i$ for which $\omega_i(a)+\sigma_iq+d-\delta$ is a region site. These candidate sites lie in an interval of diameter $S_i$ containing at most two region sites, by CQ's short-window lemma. The mass across $q<a$ is at most $6n$, since a region site and a label fix $q$. Excluding the forced maximum, the weighted-subset bound gives a mean bound $6n(w-1)/a$ and cap two. At the maximum itself the weight is $c(a)\le2$. When $a$ ranges over all possible maxima, $\sum_a c(a)\le 6n$, because $\omega_i(a)+\sigma_i a$ is strictly increasing. Also $\Pr(\max X_i=a)\le\Pr(a\in X_i)=w/P$. Hence the log moment of $c(\max X_i)$, averaged over the maximum, is bounded by $(6nw/P)(e^{2\lambda}-1)/2$. [CQ, Lemma 2](DENSITY4_CQ.md), [WR, Lemma A1](DENSITY4_WR.md).

In both cases the conditional moment on $a\ge m$ is bounded by
$$
e^{\lambda c(a)}\exp\!\left(\frac{6(w-1)\max(w-1,n)}{12m}(e^{12\lambda}-1)\right).
$$
Here $c(a)$ is always the maximum-row **WR** weight, and is zero when WW contributes. Average over $a\ge m$, bounding the remaining expectation of $e^{\lambda c(a)}$ by its unrestricted value just proved. This uses the marginal probability of the maximum only once. Now multiply over foreign pools given the target pool. Apply (2)'s conditioning argument to $Y$, dropping the target pool's good-maximum indicator for an upper bound. Using $1/m\le2/(P-1)$ yields
$$
\mathbb E[1_G e^{\lambda U}]\le
\exp\!\left(\frac{A_1}{12(P-1)}(e^{12\lambda}-1)\right),\qquad
 A_1=2(n-1)(w-1)+(k-1)\left[12(w-1)\max(w-1,n)+6nw\right]. \tag{4}
$$
For the first-moment bound, sum the same expectations directly. Conditional on $a\ge m$, the WW expectation is at most $6(w-1)^2/m$ and the unforced WR expectation is at most $6n(w-1)/m$. They occupy disjoint difference ranges. The extra maximum-row WR expectation, with the indicator included, is at most $6nw/P$. Including $Y$ gives $\mathbb E[1_GU]\le A_1/(P-1)$. This proves both hypotheses of (3) for $k>1$. For $k=1$, (2) handles the entire random part without a good-maximum event.

**The fixed difference counts.** For a target in pool $j$ and every difference $g>0$, put
$$
R_j(g)=\sum_{i\ne j}\left(\mathrm{rr}_i(g)+w[\,g\in\mathrm{diff}(D_i)\,]\right).
$$
Then $R=R_j(\delta)$ in (1). Region pairs contribute at most 20 per foreign pool at $h=3$, with total mass $\binom n2$ in each pool. The label-difference sets of distinct pools are disjoint, so the short WW contribution at any one difference is at most $w$. For $C=(k-1)\binom n2$, $J=15(k-1)$ and $K=20(k-1)$, the number of differences with $R_j(g)\ge u$ is at most
$$
H(u)=
\begin{cases}
0 & u>K+w,\\
\min\{\lfloor(C+Jw)/u\rfloor,\ J+[u\le K]\lfloor C/u\rfloor\} & 1\le u\le K+w .
\end{cases} \tag{5}
$$
The first count divides total mass by $u$. The second counts the at most $J$ short differences, then uses only region mass on their complement. [WR, Lemma B1](DENSITY4_WR.md).

Fix the other seats in the **target** pool. As its named seat $p$ increases, the maximum and $\omega_j$ are nondecreasing, so $\omega_j+\sigma_jp+d-r$ strictly increases. Thus at most $H(u)$ of the $P-w+1$ remaining values can give $R\ge u$, regardless of region spans. For integers $t,u\ge1$ with $t+u=T$, $F\le1$ gives the pointwise implication
$$
\ell\ge T\quad\Longrightarrow\quad U\ge t\ \text{or}\ R\ge u. \tag{6}
$$
For $k>1$, $4dk\le2^w$, any $P$ at least
$$
\max\{Q(A_1,12,t,2d),\ w-1+4dNH(u)\} \tag{7}
$$
makes $\Pr(\exists\text{ within-pool WR target of load }\ge T)\le1/d$. Indeed, the three probabilities for $G^c$, a large $U$ on $G$, and a large $R$ are at most $1/(4d),1/(2d),1/(4d)$ respectively. The table uses $d=2$ and a split near the crossing of the two requirements in (7).

**When the fixed data are known**, one can use the actual heavy differences. On $G$ the target difference exceeds both $\rho_j$ and $\sigma_j\lfloor P/2\rfloor+S_j$. For each $j$ let $D_{j,u}$ be the largest $g>\rho_j$ with $R_j(g)\ge u$, taking zero for an empty set. If $\sigma_j\lfloor P/2\rfloor+S_j\ge D_{j,u}$ for each $j$, then $R<u$ throughout $G$. Taking $Q(A_1,12,T-u,4)$ and $k2^{-w}\le1/4$ suffices for probability at most $1/2$. Section 1's profile column minimizes this certificate over $1\le u<T$, freezing the original rulers and regions and redrawing only the positions at the stated $P$. For $k=1$ it uses (2). On the $L=8,k=2$ design this yields $P=44{,}330$, below the sampled $65{,}536$. The probability bound therefore already applies at the original range for that fixed design.

**Consequence for growing $T$.** For fixed $k$ the complete within-pool WR class admits $P=O_k(T)$, uniformly in the fixed data. For example, take even $T\ge n$, $t=u=T/2>20(k-1)$ and $d=2$. Then $H(u)\le15(k-1)$. As soon as $8k\le2^w$ and $T/2\ge12\log_2(4N)$, (3) and (7) suffice with
$$
P=\max\{w,\ 1+\lceil11A_1/T\rceil,\ w-1+120N(k-1)\}.
$$
Indeed $(4N)^{12/t}\le2$, so the second certificate in (3) holds at $x=\lceil 11A_1/T\rceil$. Here $A_1=O(kT^2)$ and $N=6kwn$. For $k=1$ the same growth bound follows directly from (2) and (3).

## 4. All targets meeting a wheel [proved on paper]

A two-wheel target in one row has a deterministic lower bound. For $g\in\mathrm{diff}(D_j)$ put
$$
B_j(g)=w-1+\sum_{i=1}^k \mathrm{rr}_i(g).
\tag{8}
$$
The same pair of labels in each other row supplies $w-1$ distinct rectangles. Every region pair at $g$ supplies a further distinct four-set. This holds in the owning pool and all foreign pools, for every draw. Thus a necessary condition is $B_j(g)<T$ for every $j,g$. This test can be done before drawing positions. [WHEEL, same-position identity](DENSITY4_WHEEL.md).

**Sufficiency.** Fix $h=3$ and $T\ge16$. Use the following four events, with the seat numbers of §2. Each choice counted below has probability at most $1/(P-w+1)$, except for the factor two in the second line. Write $D=\binom n2+(k-1)\binom{6w+n}2$.

| Event | Numerator per pool |
|---|---:|
| An equality between different unordered position sums, doubles allowed | $3\binom w4+3\binom w3$ |
| A WW difference across two positions matches an own RR difference or any foreign pair difference | $2\cdot36\binom w2 D$ |
| A same-row label difference matches a foreign WR difference | $15(k-1)6wn$ |
| A WR difference matches a foreign WR or RR difference | $6wn(k-1)(6wn+\binom n2)$ |

For the first line, distinct seat values exclude coincidences with a common index. Four distinct seats have three pairings, and three distinct seats have three choices of midpoint. Freeing one seat in the resulting linear equation leaves at most one value. For the second line, select the two seats, one of 36 ordered label assignments and a partner pair. After freezing the other seats and the foreign pools, the absolute difference is the absolute value of a nonconstant affine function of the free seat, with at most two solutions. Both wheels use the same translation, which cancels. For the third line there are just 15 short differences per source ruler. Free the seat of the foreign WR pair and apply strict monotonicity as in (6). For the fourth line free the seat of the source WR pair while fixing the entire foreign pool. This again gives at most one solution. These counts permit overlaps between events. Global shifts of pools cancel in all the differences.

Let $C_{\rm all}$ be $k$ times the sum of this table's second column. With probability at least $1-C_{\rm all}/(P-w+1)$, none of these events occurs. On that event the surviving four-sets can be counted explicitly.

* Within a pool, an all-wheel equality forces equality of position sums and equality of label sums because a label-sum discrepancy has magnitude at most $2S_j<\sigma_j$. The positions and labels are both Sidon with doubles. A four-set of distinct sites must therefore be the rectangle on two positions and two different labels. One row pair lies in $w-1$ such rectangles. A pair spanning two positions lies in five rectangles if its labels agree and one if they differ.
* The second event excludes every RR match for a two-position wheel pair, and every foreign match for it. It also excludes $Y>0$ for a WR pair, since such a term requires a two-position WW difference to equal an own RR difference. The foreign positive-gap WW, same-row WW, WR and RR matches for a WR pair are excluded by the second, third and fourth events. Hence its load is $F\le1$.
* For a same-row WW target the foreign same-row WW term is zero by disjointness of the rulers' difference sets. The second and third events exclude the foreign two-position WW and WR terms. Its load equals (8). Thus every within-pool target meeting a wheel has load below $T$ if the fixed test passes.
* In a four-set meeting two pools and containing a wheel, the only remaining possibility is a same-row WW pair matched to a foreign RR pair. A target with a wheel in each of the two pools has load zero. For a target with one specified wheel site in one pool and one specified region site in the other, there are five choices for the second wheel label. Each fixes an absolute difference and at most two partners for the region site. Its load is at most ten.

Consequently
$$
P_{\rm all}=w-1+2C_{\rm all} \tag{9}
$$
gives probability at most $1/2$ that any target meeting a wheel reaches $T$, for *every* fixed design passing (8). The bound pays for excluding even a single coincidence of each listed kind. If (8) fails, the corresponding probability is one for every $P$.

**Obstruction and admissible designs.** Take $D_0=(0,1,4,10,12,17)$ and $D_1=198D_0$. The former pool has helper step $18$ and first positive helper index $11$. Every one of its ten records supplies two region pairs with difference $18\cdot11=198$, one on each side. This is a label difference of $D_1$. At $T=36$ its same-row pair has load at least $(33-1)+20=52$. **[exact computation]** The checker builds both regions with the ordinary record construction and verifies the 20 matches. Thus the constraint in (8) is material even at $k=2$.

For examples passing (8) at every table size, write $E=(0,1,4,10,12,17)$ and choose $D_j=(100k+j)E$ for $0\le j<k$. For each unscaled difference $b\in[1,17]$ its possible multiples lie in $[100kb,100kb+b(k-1)]$, disjoint as $b$ varies, and are distinct across $j$. The ratio $S_{\max}/S_{\min}<1.01$. With helper indices $0,11,24,34$, a within-record nonmark difference is at least $10(S_j+1)$. Sites in different records have separation at least the record width plus one, also greater than $S_{\max}$. Thus the only region pair at a ruler difference is the owning mark if present, and $B_j(g)\le w<T$. To obtain admissible record indices, place each new record far enough out that the differences from its endpoints to preceding mark sites in its pool exceed all previously used mark differences and $S_{\max}$. Within this new batch, equality between differences from different new endpoints would require two earlier marks at the new mark length, excluded by the distinct lengths and the large between-record gaps. Enlarge the index again to avoid the finitely many violations of the Sidon-with-doubles condition on indices. This induction also works when starting a new pool, retaining the earlier pools' used differences. Thus (9)'s numeric column is attainable as a sufficient bound across the entire grid.

## 5. Sufficient $P/T$ [exact computation of proved bounds]

The WRIN grid uses $L=6,8,10,16,32,64$, $k=1,2,4,8$. TAIL uses $L=4,6,8,10,16,32$, $k=2,4,8,64$. Each has 24 rows. Their union below covers both. Columns give the following thresholds divided by $T$.

* $P_Y$ is CQ's $c=2$ within-pool bound for $Y$ at $T/2$. The threshold $P_Z$ uses POISSON_GEN's positive-gap WW bound at $T/2$, $H=6(k-1)$, with TAIL's original count of at most $18kw^2$ targets. Each is the published per-class comparison evaluated at this row. In particular the number of WR targets in the new calculation is $N=6kwn$.
* $P_{\rm core}$ controls $F+Y+Z$ at $T$, $P_{\rm WR}$ controls the entire load of every within-pool WR target at $T$, and $P_{\rm all}$ controls all targets meeting a wheel when (8) passes. Each new column uses a **single** failure budget of $1/2$ for its target family.
* The log records exact integer thresholds and the $t,u$ used in (7). Only the displayed ratios are rounded. A ratio just below one can mean $P=w=T-3$.

| $L$ | $k$ | $P_Y/T$ | $P_Z/T$ | $P_{\rm core}/T$ | $P_{\rm WR}/T$ | $P_{\rm all}/T$ |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 506.19 | 23029 | 1862.7 | 5.1106e+06 | 3.6539e+07 |
| 4 | 4 | 601.94 | 1.1619e+05 | 4082.3 | 3.0139e+07 | 2.0148e+08 |
| 4 | 8 | 715.81 | 4.5595e+05 | 9673.9 | 1.4065e+08 | 9.1658e+08 |
| 4 | 64 | 1203.8 | 1.952e+07 | 1.6012e+05 | 1.0127e+10 | 6.4858e+10 |
| 6 | 1 | 67.111 | 0.91667 | 20 | 20 | 6.6817e+06 |
| 6 | 2 | 72.5 | 1137.6 | 165.53 | 1.2742e+06 | 2.0947e+08 |
| 6 | 4 | 78.306 | 4299.9 | 393.69 | 7.6454e+06 | 1.2033e+09 |
| 6 | 8 | 84.556 | 12641 | 910.25 | 3.4102e+07 | 5.5443e+09 |
| 6 | 64 | 106.53 | 2.2753e+05 | 10636 | 2.4553e+09 | 3.9577e+11 |
| 8 | 1 | 25.016 | 0.95312 | 9.1875 | 9.1875 | 1.3064e+07 |
| 8 | 2 | 26.125 | 303.64 | 65.188 | 1.098e+05 | 9.0272e+08 |
| 8 | 4 | 27.281 | 1037.3 | 166.88 | 3.7332e+06 | 5.3118e+09 |
| 8 | 8 | 28.484 | 2756.3 | 386.03 | 1.7129e+07 | 2.4649e+10 |
| 8 | 64 | 32.438 | 36635 | 4016.3 | 1.2134e+09 | 1.768e+12 |
| 10 | 1 | 13.05 | 0.97 | 5.32 | 5.32 | 2.1403e+07 |
| 10 | 2 | 13.41 | 152.14 | 41.19 | 1.1174e+05 | 3.0693e+09 |
| 10 | 4 | 13.79 | 495.99 | 110.49 | 6.7046e+05 | 1.8244e+10 |
| 10 | 8 | 14.18 | 1257.7 | 256.11 | 1.1353e+07 | 8.4912e+10 |
| 10 | 64 | 15.41 | 14527 | 2527.7 | 8.0384e+08 | 6.1027e+12 |
| 16 | 1 | 4.0156 | 0.98828 | 1.8555 | 1.8555 | 6.0633e+07 |
| 16 | 2 | 4.0586 | 65.145 | 24.219 | 1.1385e+05 | 4.6119e+10 |
| 16 | 4 | 4.1016 | 201.89 | 69.195 | 6.831e+05 | 2.7623e+11 |
| 16 | 8 | 4.1484 | 486.62 | 160.96 | 3.1878e+06 | 1.2884e+12 |
| 16 | 64 | 4.2852 | 4828 | 1501.4 | 4.3597e+08 | 9.2735e+13 |
| 32 | 1 | 0.99707 | 0.99707 | 0.99707 | 0.99707 | 4.9617e+08 |
| 32 | 2 | 0.99707 | 40.068 | 18.32 | 1.1486e+05 | 2.8217e+12 |
| 32 | 4 | 0.99707 | 121.18 | 54.257 | 6.8918e+05 | 1.6926e+13 |
| 32 | 8 | 0.99707 | 285.07 | 126.49 | 3.2162e+06 | 7.8984e+13 |
| 32 | 64 | 0.99707 | 2628.9 | 1148.6 | 2.8033e+08 | 5.6866e+15 |
| 64 | 1 | 0.99927 | 0.99927 | 0.99927 | 0.99927 | 1.8052e+10 |
| 64 | 2 | 0.99927 | 34.621 | 16.972 | 1.1512e+05 | 1.7875e+14 |
| 64 | 4 | 0.99927 | 104.07 | 50.751 | 6.9069e+05 | 1.0723e+15 |
| 64 | 8 | 0.99927 | 243.33 | 118.39 | 3.2232e+06 | 5.0041e+15 |

**[exact computation]** Across seven hosts the checker verifies every one of 786,600 within-pool and 688,704 cross-pool targets meeting a wheel. It independently reconstructs the donor counts when removing the maximum row, verifies the cap two on each single-row WR weight and (5) at every attained load level, and checks (1) and (6) pointwise for every within-pool WR target. In the $L=6,k=4$ host the largest WR load, 12, is entirely foreign positive-gap WW. On the same host the largest two-position WW load, 21, consists of one own rectangle and 20 foreign RR partners.

**[open]** Sharper thresholds for full acceptance by the terminal construction, which also checks pairs with only region endpoints and the subsequent refinement, are outside these initial-load certificates. The table gives no estimate of the median threshold over seeds.

Seed survey (P6χ2): [DENSITY4_JOINT_SEEDS](DENSITY4_JOINT_SEEDS.md) measures (8) and the least passing grid $P$ over seeds 1–10.

## Reproduction

Run these commands from this directory with Python 3 and assertions enabled.

```sh
python3 -IB density4_joint.py > /tmp/density4_joint.log
cmp density4_joint.log /tmp/density4_joint.log
```

One run took 49.82 s wall with peak RSS 129,628 KiB. The script uses the repository's WRIN, CQ, TAIL, POISSON_GEN, TWOPOS, WR and original host code. [Checker](density4_joint.py), [committed output](density4_joint.log).
