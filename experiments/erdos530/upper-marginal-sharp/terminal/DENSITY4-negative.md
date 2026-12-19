# Why three natural host families don't beat DENSITY2 (Erdős #530, BOUND P6 side note)

Context: [DENSITY2](DENSITY2.md) packs $t=\Theta(m^{19/24}(\log m)^{-1/3})$ isolated five-wheels with $m=\sqrt M$ and $L=\lceil m^{1/8}\rceil$. [DENSITY3](DENSITY3.md) shows that block layouts cannot do better than $m^{19/24}$, except possibly through near-Sidon blocks. This note collects negative findings from P6 (t-c96b0227a8, posts 51992 and 52002). It explains why three ways of removing the $(\log m)^{-1/3}$, or of going past $m^{19/24}$, fail as designed. It also records the two elementary upper bounds.

**Scope.** This note **does not close any DENSITY3 [open] case.** The irreducible near-Sidon block and non-block hosts stay open, and **P6 (t-c96b0227a8) stays open**. Items 1–3 are heuristics about specific constructions, not impossibility theorems. Item 4 is a pair of proved but weak bounds. Item 5 is a seeded sampler for item 1.

Notation as in DENSITY2/DENSITY3: $T$ and $V$ are the fourth and fifth thresholds, $\Delta$ is the final maximum degree, a site is $63\pi+D_x$ with $D=(0,1,3,7,15,31)$, and $W_0$ is the width of one unscaled pool block.

## 1. Dilation schemes keep the divisor log [heuristic, with one [paper proof] step]

**Scheme.** Pool $j$ is the block $s_j\cdot B_0$ (DENSITY2's one-pool block $B_0\subseteq[0,W_0]$, dilated by $s_j$), with $s_j$ drawn from a family $F\subseteq[S,2S)$. The blocks sit at Erdős–Turán indices with radix $R>4SW_0$, as in DENSITY2, which takes $F$ = primes above $W_0$. The question is whether $F$ = 62-rough integers (no prime factor $\le 62$), which are denser than primes, avoid the cost $\log k$.

**(1a) Marks never collide across blocks [paper proof].** An edge of $B_0$ joins two sites at one position, so its length is $d=D_y-D_x\in[1,31]$. Suppose $s_id=s_j\ell$ with $i\ne j$ and $\ell\le W_0$. Put $G=\gcd(s_i,s_j)$, $a=s_j/G$ and $b=s_i/G$, so $bd=a\ell$ with $\gcd(a,b)=1$, hence $a\mid d$. Every prime factor of $a$ divides $s_j$, hence is $>62$, so $a=1$ (as $d\le31$). Then $s_j\mid s_i$, and two distinct elements of $[S,2S)$ cannot divide one another (their ratio would be an integer $\ge2$). So $s_i=s_j$, a contradiction. Hence no edge length of one block equals any length of another block. By DENSITY3 Lemma 1, no cross four-set contains an edge, so marks and edge pairs keep their one-block loads.

**(1b) Cross nonedge coincidences [heuristic].** By DENSITY3 Lemma 1, the alive cross four-sets between blocks $i,j$ are the ordered equal-length pairs, $C(s_i,s_j)=\sum_{u\ge1}H(au)H(bu)$, where $H(\ell)$ counts nonedge pairs of $B_0$ at difference $\ell$, $G=\gcd(s_i,s_j)$, $a=s_j/G$ and $b=s_i/G$. The sum is empty unless $\max(a,b)\le W_0$, i.e. unless $G\ge S/W_0$.

Counting. For coprime $a\ne b$, the ordered pairs $(s_i,s_j)\in[S,2S)^2$ with $s_i/s_j=b/a$ are $s_i=bG'$ and $s_j=aG'$ with $G'\in[S/\min(a,b),\,2S/\max(a,b))$. There are $S\varphi(a,b)$ of them, where $\varphi(a,b)=\max(0,\,2/\max(a,b)-1/\min(a,b))$, so $\varphi>0$ only when $\max<2\min$. For $F$ = 62-rough integers (density $\theta=\prod_{q\le61}(1-1/q)\approx0.13$), $a$, $b$ and $G'$ must all be rough. That gives $\approx\theta S\varphi(a,b)$ pairs out of $(\theta S)^2$, so the probability is $\varphi(a,b)/(\theta S)$.

**Assumption (A):** $\sum_uH(au)H(bu)\approx(W_0/\max(a,b))\,\bar h^2$ with $\bar h=P/W_0$, where $P$ is the number of nonedge pairs of $B_0$. In words, the histogram is uncorrelated along two different multiplier progressions.

For fixed $A=\max(a,b)$, the rough $\min$ values in $(A/2,A)$ contribute $\sum(2/A-1/\min)\approx\theta\int_{1/2}^1(2-1/x)\,dx=\theta(1-\ln2)$. Summing $\theta(1-\ln2)\cdot\bar h^2W_0/A^2\cdot A$ over rough $A\in(62,W_0]$ (density $\theta$), for both orders of $(a,b)$, gives

$$\mathbb E\,C(s_i,s_j)\;\approx\;2(1-\ln2)\,\theta\,\frac{\bar h^2W_0}{S}\,\ln\frac{W_0}{62}\;=\;\frac{\rho^2W_0}{S}\ln\frac{W_0}{62},\qquad \rho^2:=2(1-\ln2)\theta\bar h^2 .$$

For all integers in $[S,2S)$ the same computation gives $2(1-\ln2)\frac{6}{\pi^2}\frac{\bar h^2W_0}{S}\ln W_0$. For primes $>W_0$ it gives $0$. The factor $\ln(W_0/62)$ is the harmonic sum over the possible reduced ratios $a/b$, i.e. over the common divisors $G\in[S/W_0,S/62]$. It is a factor $\asymp\log W_0$ above random sets of the same size, for which the expectation would be $\approx\bar h^2W_0/S$ up to a constant.

**Consequence [heuristic].** Sum over the $\binom k2$ block pairs. The alive cross four-sets number $\approx\frac{k^2}{2}\cdot\frac{\rho^2W_0}{S}\ln\frac{W_0}{62}$. At termination they are at most $Q_a<nV/4$ with $n\approx6kT$ (DENSITY3 Lemma 2). Hence

$$S\;\gtrsim\;\frac{\rho^2W_0\ln(W_0/62)}{3TV}\,k .$$

With DENSITY2's sizes ($P\approx18T^2$, $W_0\approx126T^2/g$, $g\approx L/23$, $V\ge LT$) the coefficient is $\rho^2W_0/(3TV)=2(1-\ln2)\theta P^2/(3W_0TV)=O(gT/V)=O(1)$, so $S\gtrsim c\,k\log W_0$. Also $W_0=O(L^3)=m^{3/8+o(1)}$, so $\log W_0\asymp\log m$. The largest site is $\asymp k^2SW_0\asymp k^3W_0\log m$, which is the same order as DENSITY2's $k^3\log k\cdot W_0$. **The $(\log m)^{-1/3}$ stays.** The constant $c$ is small (item 5 measures $\mathbb E\,C$ at $\approx 2$–$3\times$ the prediction, still tiny), so at any practical $L$ rough dilations beat the primes. The loss is asymptotic only. Restricting the scalings to integers with few divisors in $(62,W_0]$ thins $F$ by a $\log\log/\log$-type factor and does not remove the log either. *Assumed:* (A), independence of the $s_j$ draws, and average-to-maximum vertex load comparable (not proved; item 5 shows the per-pair counts are heavy-tailed).

## 2. Non-dilation pools need distinct record lengths [Lemma: paper proof; cost: heuristic]

**Lemma 2.1 [paper proof].** Let $Q\ge p$ be prime, $\lambda\not\equiv0\pmod Q$, $Y\ge1$, and $c_i=Yi+(\lambda i^2\bmod Q)$ for $0\le i<p$. Then DENSITY2's Lemma 1 holds with $K=2\lfloor(2Q-2)/Y\rfloor+1$.

*Proof.* Repeat DENSITY2's proof with $\rho_i=\lambda i^2\bmod Q\in[0,Q-1]$. In (1), $Y\kappa=(\rho_e+\rho_f)-(\rho_a+\rho_b)\in[-(2Q-2),2Q-2]$, so $\kappa$ takes at most $K$ values. For each $\kappa$, $i_e+i_f$ is fixed and $\lambda(i_e^2+i_f^2)\bmod Q$ is fixed. As $\lambda$ is invertible, $i_e^2+i_f^2\bmod Q$ is fixed, so $\{i_e,i_f\}$ is the root pair of a fixed quadratic over $\mathbb F_Q$ ($Q$ odd). Indices below $p\le Q$ are determined by their residues. Parts (2)–(4) follow in the same way: each step divides by $2$, by $\lambda$ or by $i_e-i_f\ne0$ in $\mathbb F_Q$. $\square$

So pools with independent random $\lambda_j$ keep bounded energy, and their cross-pool position differences look random rather than dilation-correlated. The obstruction is the record (mark) lengths.

**(2a) Records [paper proof].** In DENSITY2 a record pair of length $d=D_y-D_x\le31$ gets load exactly $T$ from the $w$ wheels and $h$ dummies of its own pool. If $k'$ pools in one block use the same labels $D$, every wheel edge of length $d$ in all of them is a rectangle partner, giving load $k'T$. So pools sharing lengths need distinct edge lengths.

**(2b) The two fixes and their cost [heuristic].**
1. *Scale the pool:* sites $s_j(63c+D_x)$. This is a dilation again, and item 1's divisor sum returns: whatever the positions, $C(s_i,s_j)=\sum_uH_i(au)H_j(bu)$ is non-zero only through common divisors $G\ge S/W_0$, so the same $\ln(W_0/62)$ appears. (Different $\lambda_j$ change $H_i,H_j$ but not the count of ratio classes.)
2. *Scale only the labels:* sites $r\,c+s_jD_x$, with $s_j$ 31-rough and distinct and $r>124S$, so that label sums $s_j(D_x+D_y)\le62\cdot2S$ never carry into the position digit. Edge lengths $s_j(D_y-D_x)$ are then pairwise distinct across pools (1a's argument with $31$ in place of $62$). A cross-block coincidence $r\Delta c+s_j\Delta D=r\Delta c'+s_i\Delta D'$ forces $\Delta c=\Delta c'$ and $s_j\Delta D=s_i\Delta D'$, hence $\Delta D=\Delta D'=0$: only same-label pairs with equal position difference meet. Their expected number at a vertex is $\approx12kp^3/W_c$ for random $\lambda_j$ (positions in $[0,W_c]$), so $W_c\gtrsim12kT^3/V$. With one pool per block (a block layout), each block is $\gtrsim r W_c\gtrsim 124\cdot6.5\,k\cdot12kT^3/V\propto k^2$ wide, because $S\ge k/\theta_{31}$ distinct 31-rough labels are needed ($\theta_{31}=\prod_{q\le31}(1-1/q)\approx0.153$). With $b=k$ blocks, $M\ge2Wb^2\propto k^4$, against DENSITY2's $k^3\log k$. **That is worse.** Putting all $k$ pools in one block instead makes it the single near-Sidon block of DENSITY3, where mixed-pool four-sets $r(\ldots)+s_iD+s_jD'$ appear. That is item 3's [open] core, and the estimate above does not apply to it.

*Assumed:* random-like cross differences for independent $\lambda_j$ (not proved), and the vertex-load average standing in for the maximum.

## 3. Nested blocks reduce to an irreducible near-Sidon core [heuristic]

Suppose a host is a block layout whose blocks are themselves block layouts (sub-blocks $B_{j\ell}=R'a'_{j\ell}+B'_{j\ell}$ with $R'>2\max W'$ and Sidon-with-doubles indices $a'_{j\cdot}$), and so on. DENSITY3 Lemma 1 and Lemma 3 hold at the outer level unchanged, since cross-sub-block four-sets inside one outer block count as within-block four-sets. Theorem A therefore applies to the outer blocks. Either $n\le(16M(V+2\Delta T'))^{1/3}(1+o(1))=O(m^{19/24})$, or the large outer blocks are near-Sidon ($N_j\le6W_j$, $n_j\le\sqrt{12W_j}+O(1)$).

In the second case, translate a near-Sidon outer block to $[0,W_j]$. It satisfies (H1)–(H3) on its own, because its alive four-sets are a subset of the host's and its loads are no larger. Theorem A applies again with $M$ replaced by $W_j$ and the sub-blocks as blocks: either $n_j\le(16W_j(V+2\Delta T'))^{1/3}$, which is $\ll\sqrt{W_j}$ once $W_j\gg V^2$ and so cannot give $\Theta(n_j)$ wheels in a large near-Sidon block, or the sub-blocks are near-Sidon again. Each level divides the width by at least $2b'^2$, so the recursion ends after finitely many levels at a block that is **not a non-trivial block layout**: an irreducible near-Sidon core $U\subseteq[0,W]$ with $|U|\approx c\sqrt W$, almost all nonedge differences distinct, and $\Theta(|U|)$ wheels required. That core is exactly DENSITY3's [open] case, so nesting adds nothing beyond it.

*Assumed (why this is a heuristic):* Theorem A's $(1+o(1))$ terms need $b\to\infty$ and blocks of $\ge2\Delta+2$ live sites at every level. A nested host with bounded branching at some level, or small sub-blocks, needs the $\sigma$-version (Theorem B) at that level. The reduction is not formalised for mixed cases.

## 4. Two elementary upper bounds [paper proof]

Setting: the final state of the refinement, with live set $U$ and isolated five-wheels (vertex-disjoint, no edge between two wheels), and (H2) (no triples), so a four-set of live sites is alive iff none of its six pairs is an edge. At termination every live pair has alive load $<T$ (DENSITY3 Lemma 2). $\Delta$ is the final maximum degree.

**Bound 4.1.** Call a **translate layout** a host where the $t$ wheels are split into $k$ pools, each pool $j$ consisting of translates $x+P_j$ ($x\in X_j$) of one 6-point pattern $P_j$ with a fixed wheel structure. Then $|X_j|\le T$ for all $j$, so $t\le kT$.

*Proof.* Fix $j$ and $x\in X_j$, and let $\{x+p,x+q\}$ be a rim nonedge of the wheel $x+P_j$ (a five-wheel has five). For every $x'\in X_j\setminus\{x\}$, the sites $x+p,x+q,x'+p,x'+q$ are distinct because the wheels are vertex-disjoint, and $(x+q)-(x+p)=(x'+q)-(x'+p)$, so they form an additive four-set. Its pair $\{x'+p,x'+q\}$ is a rim nonedge of the wheel $x'+P_j$, and its four cross pairs join two different wheels, hence are nonedges. So it is alive. Different $x'$ give different four-sets. The alive load of $\{x+p,x+q\}$ is therefore $\ge|X_j|-1$, and it is $<T$, so $|X_j|\le T$. Summing over pools, $t=\sum_j|X_j|\le kT$. $\square$

**Bound 4.2.** If every wheel has width (largest minus smallest site) at most $H$, then $5t\le(T+4\Delta+2)H$. This holds for any host, not only translate layouts.

*Proof.* For $\delta>0$ let $R(\delta)$ be the number of nonedge pairs of $U$ with difference $\delta$. Fix one such pair $\{u,u+\delta\}$. For every other such pair $\{v,v+\delta\}$ with $v\notin\{u-\delta,u,u+\delta\}$ the four sites are distinct and $u+(v+\delta)=(u+\delta)+v$, so they form a four-set. It is alive unless one of $\{u,v\},\{u,v+\delta\},\{u+\delta,v\},\{u+\delta,v+\delta\}$ is an edge. Each edge at $u$ or at $u+\delta$ excludes at most two values of $v$ (namely $v$ or $v+\delta$ equal to its other end), so at most $2\cdot2\Delta$ values of $v$ are excluded. With the two values $v=u\pm\delta$ this gives $R(\delta)-1\le(T-1)+4\Delta+2$, i.e. $R(\delta)\le T+4\Delta+2$. The $5t$ rim nonedges of the wheels are distinct nonedge pairs with differences in $[1,H]$, so $5t\le\sum_{\delta=1}^HR(\delta)\le(T+4\Delta+2)H$. $\square$

Neither bound gives $t\le m^\alpha$ with $\alpha<1$ unless $k$ or $H$ is restricted in advance: one-wheel pools make 4.1 trivial ($k=t$), and $H$ can be as large as $M$. P6's re-scope (52002) asks for bounds that beat both of these in some range.

## 5. Sampler for item 1 [computation]

[density4_dil.py](density4_dil.py) builds the unscaled block $B_0$ of one DENSITY2-like pool (positions $c_i=Yi+(i^2\bmod p)$, $Y=\lceil2p/g\rceil$, six labels per position; no records or dummies) and its full pair-difference histogram $H$, an upper proxy for the nonedge histogram. For random ordered pairs of distinct scalings from three families in $[S,2S)$ (all integers, 62-rough, primes), it computes $C(s_i,s_j)=\sum_uH(au)H(bu)$ exactly and compares the mean with item 1's prediction. It reports, per seed and pooled, the mean, the quantiles, the number of non-zero samples, and the median and quantiles of the non-zero values. Stdlib only, seeded with `random.Random`.

Command (both rows; the log is their concatenation):

```
(python3 -I density4_dil.py 31 2 200000 100000 1 2 3 4 5; python3 -I density4_dil.py 61 2 800000 100000 1 2 3 4 5) > density4_dil.log
```

Runtime: 3.8 s wall, 26 MB peak RSS (first row); 9.2 s, 58 MB (second row). Rerunning reproduced [density4_dil.log](density4_dil.log) byte for byte.

| $p$ | $W_0$ | $S$ | family | predicted mean | measured mean (pooled, $5\times10^5$) | ratio | per-seed means | q50 / q99 / q99.9 / max | non-zero samples (median, q10–q90 of non-zero) |
|---|---|---|---|---|---|---|---|---|---|
| 31 | 58,684 | 200,000 | all | 0.1033 | 0.3218 | 3.11 | 0.19–0.50 | 0 / 2 / 24 / 9,732 | 8,636 (2, 1–12) |
| 31 | 58,684 | 200,000 | 62-rough | 0.0140 | 0.0336 | 2.40 | 0.030–0.036 | 0 / 0 / 5 / 327 | 1,244 (4, 1–37) |
| 31 | 58,684 | 200,000 | primes | 0 | 0 | — | 0 | 0 / 0 / 0 / 0 | 0 |
| 61 | 230,674 | 800,000 | all | 0.1114 | 0.3175 | 2.85 | 0.23–0.44 | 0 / 1 / 24 / 11,661 | 8,109 (2, 1–12) |
| 61 | 230,674 | 800,000 | 62-rough | 0.0160 | 0.0492 | 3.06 | 0.036–0.063 | 0 / 0 / 5 / 897 | 1,268 (4, 1–22) |
| 61 | 230,674 | 800,000 | primes | 0 | 0 | — | 0 | 0 / 0 / 0 / 0 | 0 |

Reading:
- The data are heavy-tailed. The median is $0$ in every row, because a pair contributes only when $\gcd(s_i,s_j)\ge S/W_0$. The mean is carried by the rare pairs with a large common divisor (max/mean $\approx3\times10^4$ for "all"). The per-seed means for "all" vary by a factor of $2.7$, so pooled means are the meaningful comparison.
- The prediction has the right order: measured/predicted is $2.4$–$3.1$, and it is about the same for both families and both sizes ($W_0$ grows about 4× and $S$ 4×). The constant offset is expected from assumption (A). $H$ lives on about half of the residues mod 63, and for $a,b$ coprime to 63 the residues of $au$ and $bu$ are correlated, so (A) underestimates by a constant factor. This is a measured discrepancy, not a fitted one.
- Primes above $W_0$ give exactly $0$, as DENSITY2's independence argument says.
- What this does **not** show: the logarithmic growth itself. Two sizes cannot separate $\ln W_0$ from a constant; the log rests on the counting argument in item 1. The run also uses the full pair histogram rather than the nonedge histogram of a terminal state, and it does not run the refinement.

## Summary

| item | claim | status |
|---|---|---|
| 1a | 62-rough dilations: no mark/edge length collides across blocks | [paper proof] |
| 1b | cross nonedge coincidences $\approx(\rho^2W_0/S)\ln(W_0/62)$, so $S\gtrsim k\log W_0$ and the $(\log m)^{-1/3}$ stays | [heuristic] |
| 2 | Lemma 1 for $c_i=Yi+(\lambda i^2\bmod Q)$ with $K=2\lfloor(2Q-2)/Y\rfloor+1$ | [paper proof] |
| 2 | pool scaling brings the log back; label scaling needs $r>124S$ and gives $M\propto k^4$ in a block layout | [heuristic] |
| 3 | nested blocks reduce to an irreducible near-Sidon core | [heuristic] |
| 4 | $t\le kT$ (translate layouts), $5t\le(T+4\Delta+2)H$ | [paper proof] |
| 5 | sampler: measured/predicted $2.4$–$3.1$, heavy-tailed, primes give 0 | [computation] |

No DENSITY3 [open] case is closed by this note, and P6 (t-c96b0227a8) stays open.
