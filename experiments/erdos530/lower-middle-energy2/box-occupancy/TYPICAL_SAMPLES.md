# Shared translates of Sidon templates for typical digit samples

For most fixed samples of $n$ rows drawn from a much larger digit set, a list of order $p$ has vanishing probability of a large deviation under one shared shift. All the templates can be chosen after seeing the sample and its linear projection. The result also applies to the largest integer Sidon subset in the full preimage of each translated template.

## Statement

Let $Y\subseteq\{0,\ldots,7\}^r$ be any fixed parent of size $M$. Choose $X$ uniformly among its $n$-element subsets, with $1\le n\le M$. For a prime $p$ put $G=\mathbb F_p^2$, $q=p^2$, $\rho=n/q$, $\theta=n/M$ and $c=1-e^{-\rho}$. Independently choose a uniform linear map $L:\mathbb F_p^r\to G$, including singular maps, and a uniform shift $z\in G$. Reduce each row modulo $p$ before applying $L$, and write $I=L(X)$.

A strict Sidon set has distinct sums of unordered pairs, including repeated summands. For every strict Sidon $T\subset G$ of size $p$, let $H_T(z)=|I\cap(z+T)|$. Encode the rows by $e(x)=\sum_{j=0}^{r-1}16^j x_j$. Let $M_T(z)$ be the largest size of a strict Sidon subset of $\{e(x): x\in X,\ Lx\in z+T\}$. For a tolerance $\delta>0$ define
$$
 F_K(X)=\mathbb E_L
   \max_{\mathcal T:\,|\mathcal T|\le K}
   \Pr_z\!\left(\exists T\in\mathcal T:
             |M_T(z)/p-c|\ge\delta\right).
$$
The maximum runs over lists of the indicated templates. An empty list has failure probability zero. For a fixed $X$, a rule can choose a maximizing list separately at each $L$, since both spaces are finite. Thus $F_K(X)$ equals the supremum of the joint failure probability over rules that see $(X,L)$ before the shared shift. An index chosen from that list after seeing $z$, including one giving the largest integer maximum, can fail only when some listed template fails.

**Theorem.** Fix $b,C,\delta>0$. Along every sequence with
$$
 r\longrightarrow\infty,\qquad
 8^r\le(49r+1)n,\qquad \rho\le b,\qquad \theta\longrightarrow0,\qquad K\le Cp,
$$
we have $\mathbb E_X F_K(X)\to0$. In particular, for each $\varepsilon>0$, the fraction of the $\binom Mn$ fixed samples for which $F_K(X)>\varepsilon$ tends to zero. Both statements hold with $H_T$ in place of $M_T$. The estimates below are uniform in the parent $Y$.

For example, take $r=2j$, $Y=\{0,\ldots,7\}^{2j}$, and use Bertrand's postulate to choose a prime between $\lfloor8^j/\sqrt{2j}\rfloor$ and twice that integer for all large $j$. Then $n=p^2$ satisfies $M/r<n\le4M/r$. This gives $\rho=1$, $8^r\le(49r+1)n$ and $\theta\to0$.

The accepted shared-shift theorem treats every fixed eligible $X$ for $K=o(p)$. It gives one comparison between $M_T$ and $H_T$ that holds for every $T,z$ at once. Here the random choice of a fixed-size sample gives the additional estimate at $K=O(p)$. Concentration at that list size for **every** eligible fixed $X$ remains open. [Shared-shift theorem and kernel comparison, task t-5daecc8428](../../../../ErdosSwarm/Erdos530TemplateConcentration.lean) · [Digit projection question](POISSON.md#simultaneous-concentration-for-a-list-of-translated-sidon-templates)

## The conditional cell means

Assume $p>14$ and $0<\theta\le1/2$, as holds eventually under the theorem. Given $L$, write $m_y=|\{x\in Y:Lx=y\}|$, with average $\bar m=M/q$. First retain each row of $Y$ independently with probability $\theta$. The occupied-cell indicators $\xi_y$ are independent conditional on $L$, since they use disjoint sets of rows. Their means are
$$
 \mu_y=1-(1-\theta)^{m_y}.
$$
We will condition this thinning on exactly $n$ retained rows after estimating the fluctuations about these means.

Distinct digit rows reduce to distinct vectors. For $x\ne x'$ the difference $x-x'$ has uniform image under $L$, by extending it to a basis. Thus $\Pr(Lx=Lx')=1/q$. Counting all diagonal and off-diagonal pairs of rows gives
$$
 \mathbb E_L\sum_y m_y^2=M+\frac{M(M-1)}q,\qquad
 \mathbb E_L\sum_y(m_y-\bar m)^2=M(1-1/q).
$$
This is the collision count used in the modular projection of the October sidon-palomar report. The ordered-pair mean is also Lean-checked. [October report, Proposition 7.2 and its box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L819) · [Kernel collision moments, task t-33048cbd50](../../../../ErdosSwarm/Erdos530KernelVariance.lean)

Write $A=-\log(1-\theta)$. Integration of $u/(1-u)$ from zero to $\theta$ gives $0\le A-\theta\le\theta^2/[2(1-\theta)]\le\theta^2$, and $A\le2\theta$. The function $e^{-v}$ is 1-Lipschitz on $v\ge0$. With $\rho=\theta\bar m$ this gives
$$
 |\mu_y-c|\le 2\theta|m_y-\bar m|+\rho\theta.
$$
Consequently the squared error $u_L^2=q^{-1}\sum_y(\mu_y-c)^2$ satisfies
$$
 \mathbb E_L u_L^2\le 8\rho\theta+2\rho^2\theta^2=:U.                 \tag{1}
$$
The field size can grow while $\rho$ tends to zero. This estimate requires only its indicated upper bound.

## Counting shifts with a large deviation

For a set $Z\subset G$ of $s$ distinct shifts put $w_y=|\{(t,z)\in T\times Z:t+z=y\}|$. Then
$$
 \sum_y w_y=ps,\qquad \sum_y w_y^2\le ps+s(s-1).                     \tag{2}
$$
In the square, pairs with the same shift must use the same template point, giving $ps$. For each ordered pair of distinct shifts $z,z'$, the nonzero difference $z'-z$ has at most one representation $t-t'$ in $T$. Indeed, equality of two such differences gives equal pair sums, and the other matching of the summands would give difference zero. Thus each ordered pair contributes at most one. This bound uses only strict Sidonicity. [Accepted translation variance and difference count](../../../../ErdosSwarm/Erdos530SidonTranslate.lean)

Fix $t>0$ as a tolerance. For each template and shift split $H_T(z)/p-c$ into the two terms
$$
 R_T(z)=p^{-1}\sum_{a\in T}(\xi_{z+a}-\mu_{z+a}),\qquad
 B_T(z)=p^{-1}\sum_{a\in T}(\mu_{z+a}-c).
$$
Suppose $R_T(z)\ge t$ for all $z\in Z$. Then $\sum_y w_y(\xi_y-\mu_y)\ge tps$. When all $R_T(z)\le-t$, this sum is at most $-tps$. For a Bernoulli variable, the log moment generating function of its centered value and its first derivative vanish at zero. Its second derivative at any real argument is the variance of a Bernoulli variable under exponential tilting, at most $1/4$. Conditional independence therefore bounds the moment generating function of the weighted centered sum by $\exp(\lambda^2\sum_y w_y^2/8)$. Exponential Markov with $\lambda=4tps/\sum_y w_y^2$ and its negative bounds the probability of the two tails together, using (2), by
$$
 2\exp\!\left(-\frac{2t^2p^2s}{p+s-1}\right)
 \le 2\exp(-t^2ps) \qquad (1\le s\le p).
$$

Take $s=\lceil 8t^{-2}\log p\rceil$, assuming $s\le p$. There are at most $q^{p+s}\le p^{4p}$ choices of $T,Z$. If any template has more than $2(s-1)$ shifts with $|R_T(z)|\ge t$, then $s$ of them have the same sign. The union bound gives probability at most $2p^{-4p}$ of this event for the independent thinning, conditional on **each** $L$.

The number $N$ of retained rows has law $\operatorname{Bin}(M,\theta)$, independent of $L$. Its mode is $n=M\theta$, by the ratio of consecutive binomial masses. Thus $\Pr(N=n)\ge1/(M+1)$, and, given $N=n$, every $n$-subset is equally likely. The simultaneous bound on $|R_T|$ therefore fails with probability at most
$$
 e_p=2(M+1)p^{-4p}                                                     \tag{3}
$$
in the fixed-size experiment, conditional on each $L$. In $R_T$ we continue to use the independent-thinning means $\mu_y$. Conditioning has preserved the event estimate, and the fixed-size cell indicators may be dependent.

For the bias, let $k>0$ be the number of shifts with $B_T(z)\ge t$, or the number with $B_T(z)\le-t$. Apply Cauchy–Schwarz to $\sum_y w_y(\mu_y-c)$ for that set of shifts. Equations (1)–(2) give the pointwise estimate
$$
 tpk\le p u_L\sqrt{pk+k(k-1)}.
$$
If $u_L^2\le t^2/2$, squaring and rearranging gives $k\le2(p-1)u_L^2/t^2$. Adding the two signs bounds the total number of shifts with $|B_T(z)|\ge t$ by $4(p-1)u_L^2/t^2$ for **every** $T$ at this $L$.

## The list and its integer preimages

On the event from (3) where the residual bound holds, if $u_L^2\le t^2/2$, every template has at most
$$
 2(s-1)+4(p-1)u_L^2/t^2
$$
shifts with $|H_T(z)/p-c|\ge2t$. A union of any $K$ of these shift sets has at most $K$ times this size. No independence among templates or their shifts enters here.

For $D_L=((X-X)\setminus\{0\})\cap\ker L$ in the reduced source space, the accepted comparison gives $0\le M_T(z)-H_T(z)\le |D_L|/2$. The lower bound follows by taking one row per occupied template cell, using the base-16 no-carry encoding. The upper bound uses the distinct killed differences of any extra representatives. For every fixed $X$ the accepted kernel estimate is
$$
 \Pr_L(|D_L|/(2p)\ge t)\le(15^r-1)/(2p^3t).
$$
This uses at most $15^r-1$ nonzero digit differences and killing probability $1/p^2$ for each. Both inputs apply to all templates and all shifts simultaneously. [Lean comparison and kernel probability bound](../../../../ErdosSwarm/Erdos530TemplateConcentration.lean)

Take $t=\delta/3$. Count each of the residual, large-bias, and kernel exceptional events once. Outside them the union estimate applies to each list, and hence to its maximum. Averaging over $X,L$ and using $\Pr_L(u_L^2>t^2/2)\le2U/t^2$ proves the finite bound
$$
 \mathbb E_X F_K(X)\le
 e_p+\frac{2U}{t^2}
 +\frac K{p^2}\left(2(s-1)+\frac{4(p-1)U}{t^2}\right)
 +\frac{15^r-1}{2p^3t}.                                                \tag{4}
$$
For plane hits one may omit the kernel term and take $t=\delta/2$.

We have $p^2\ge8^r/((49r+1)b)$, so $p\to\infty$, $s\le p$ eventually and $r=O_b(\log p)$. Thus $M\le(49r+1)bp^2$ gives $e_p\to0$. The kernel term is at most
$$
 \frac{b^{3/2}(49r+1)^{3/2}}{2t}\left(\frac{15}{8^{3/2}}\right)^r
 \longrightarrow0.
$$
Finally $U=O_b(\theta)$ by (1). For $K\le Cp$ the list contribution tends to zero with $\log p/p+\theta$. Markov's inequality over $X$ gives the asserted fraction of fixed samples. More generally (4) works whenever $K\log p/p^2\to0$ and $K\theta/p\to0$.

The theorem and the finite list estimate (4) are proved on paper. They concern the quality of one projection and a listed family of full preimages. For arbitrary real sets, the earliest proof of the lower coefficient $2/(3\sqrt3)$ found in the offline collection is the October 2026 sidon-palomar report. Park independently obtained the same coefficient. Bailleul–Riblet gave the coefficient $1/(3\sqrt3)$, and Phal–Gemini proved an upper coefficient strictly below one. The literature comparison uses the offline collection. [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Exact finite checks

Over $\mathbb F_3^2$, all 72 three-point strict Sidon sets and all 512 shift subsets satisfy (2). The difference between the upper bound and $\sum_y w_y^2$ counts exactly the ordered pairs of distinct shifts whose difference is missing from $T-T$.

For the six rows $Y=\{(i,j):i,j\ge0,\ i+j\le2\}$ and $n=2$, the checker enumerates all 81 plane maps, all 64 independent-thinning outcomes and all 15 fixed pairs. The event $N=2$ has probability $80/243$. For every output mask it compares the independent cell product with the direct row law, and the conditional count with the coefficient of $x^2$ in the product of $((1+x)^{m_y}-1)$ over the occupied cells. It verifies $\mathbb E_L\sum_y(qm_y-M)^2=432$ and bounds the squared error in (1) with rational enclosures for the exponential. For $L(i,j)=(i,0)$, the first two occupied-cell indicators have fixed-size marginals $4/5,3/5$ and joint probability $2/5$.

With this same projection, take $T=\{(i,i^2)\}$ and $Z=\{(0,0),(1,2),(0,2)\}$. The total hits $\sum_{z\in Z}H_T(z)$ have the following exact laws. The independent entries also follow from multiplying the three occupied-cell generating factors.

| Total hits | 0 | 1 | 2 | 3 | 4 | 5 | Denominator |
|---|---:|---:|---:|---:|---:|---:|---:|
| Independent thinning | 64 | 80 | 184 | 230 | 76 | 95 | 729 |
| Uniform two-row sample | 0 | 1 | 3 | 8 | 3 | 0 | 15 |

At tolerance $1/3$, precisely the translates hitting both distinct image cells are exceptional, since $0<c<2/9$. For each fixed pair of rows the map sends its difference uniformly into the nine plane cells. The three prescribed vertical offsets of the standard parabola work for each of the six differences with nonzero first coordinate, with three exceptional shifts each. When the list can depend on the map, each of the eight nonzero differences allows three exceptional shifts. Indeed, one template has at most one shift containing the pair by Sidonicity, a noncollinear triple extends any distinct pair to a template, and translating that triple places its exceptional shift anywhere. The exact failure probabilities are therefore $2/9$ and $8/27$, respectively. The checker independently maximizes the union of the bad-shift sets over all lists of up to three templates at each image, then averages the resulting counts over all 81 maps for **each** of the 15 samples.

For the integer transfer, the checker uses all twenty three-row samples from the same triangle over $\mathbb F_{17}$, four maps of ranks zero through two, the standard and sideways parabolas and all 289 shifts. Direct subset maximization in the base-16 encoding gives excesses $M_T-H_T=0,1,2$ in respectively $44\,608,1\,054,578$ cases. Each satisfies $0\le2(M_T-H_T)\le |D_L|$. [Exact checker](check_typical_samples.py) · [Root-import checks of the Lean inputs](CheckTemplateConcentration.lean)

Run from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_typical_samples.py
./scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckTemplateConcentration.lean
~~~
