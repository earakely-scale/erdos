# Where the Sidon extraction bound loses points

Let $s(A)$ be the largest size of a Sidon subset of a finite real set $A$, with repeated summands allowed, and let $\ell(n)=\min_{|A|=n}s(A)$. The affine compression proof gives $\ell(n)\ge(c_0-o(1))\sqrt n$, where $c_0=2/(3\sqrt3)\approx0.38490018$. Its sharp ceiling using the first two moments of a single cell is exactly $c_0$, even when the cell width, modulus and occupancy inequality are optimized together.

For inputs arranged in full rows there is an accepted gain over $c_0$. We tried changing the common row spacing as well as the modulus. With the accepted counting inequality and a single lower bound on the chance that three separated rows hit, the optimal spacing is exactly one. The resulting coefficient is $\sqrt{1331/7776}\approx0.41372418$. Two explicit patterns of three row starts and a third limiting pattern certify the obstruction for every fixed spacing $h\ge1/2$. [Accepted full-row proof, equations (2) and (6)](../lower-middle-energy2/full-rows/NOTES.md)

## The universal argument

The earliest proof of $c_0$ found in the supplied literature is the sidon-palomar report dated 3 October 2026 and committed on 4 October. Park obtained the coefficient independently. The earlier Bailleul–Riblet compression gave $1/(3\sqrt3)$. On the upper-bound side, Phal and Gemini constructed inputs with coefficient strictly below one. [October report and commit](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet, Theorem 2.2](https://arxiv.org/abs/2605.03181) · [Phal–Gemini, Theorem 1](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

**Reduction and sampling.** Write the elements of $A$ in a rational basis of their span and clear denominators. Applying an integer linear functional outside the finitely many hyperplanes identifying two points gives an injective integer model preserving every true pair-sum equality. A Sidon subset pulls back with the same size. For this integer input take independent uniform circle variables $\theta,t$. The phases $X_a=a\theta+t\bmod1$ and $X_b$ for $a\ne b$ are independent uniform points. Indeed $X_a$ is uniform independently of $\theta$, and $(b-a)\theta$ is uniform. [October report, two-point averaging and real transfer](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L209-L404)

**Rounding.** Take $m$ cells $I_j=[j/m,(j+\delta)/m)$ for $0<\delta\le1/2$. Retain the input in $I_j$ with label $j$. Each point survives with probability $\delta$. In any true equality $a+b=c+d$, write $m(a\theta+t)=L_a+e_a$ with $L_a$ integral and $0\le e_a<\delta$ on retained points. The integer difference of the two floor sums has absolute value strictly less than $2\delta$, so it vanishes. Reducing floors modulo $m$ gives equal label sums. The half-width is sharp for this rule. Given $\delta>1/2$, take $0<e<\min(1,2\delta-1)$, $mt=(1-e)/2$, $m\theta=(3+e)/2$ and $m\ge5$. The three retained integers $0,1,2$ have labels $0,2,3$, violating the image of $0+2=1+1$. [October report, compression and half-window example](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1337-L1373)

**One representative per occupied cell.** For the count $R$ in a specified cell, put $\mu=n\delta/m$. Pairwise uniformity gives exact equalities

$$
\mathbb E R=\mu,\qquad
\mathbb E\binom R2=\binom n2(\delta/m)^2,\qquad
\Pr(R>0)=\mathbb ER-\mathbb E\binom R2+\mathbb E G(R),                 \tag{1}
$$

where $G(0)=0$ and $G(r)=(r-1)(r-2)/2$ for $r\ge1$. Thus replacing occupation by the first two terms loses exactly $\mathbb EG(R)$ per cell. A double collision costs exactly one point. Only occupancies of three or more make that estimate strict. [October report, compression and progression surplus](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L245-L293) · [Accepted occupancy identity](../beyond2/NOTES.md)

**Extraction.** For $m=q^2+q+1$, a Singer Sidon set has $b=q+1$ labels. Translating it uniformly meets an occupied label with probability $b/m$. Keeping one representative in each hit label gives a Sidon set by preservation of equalities and injectivity on the chosen labels. All cells have the same law, so $s(A)\ge b\Pr(R>0)$. The density factor is an exact average. For any cyclic Sidon template, uniqueness of nonzero ordered differences gives $b(b-1)\le m-1$, hence Singer attains the largest possible leading factor. Park obtains the same average bound with a Ruzsa template of size $q-1$ modulo $q(q-1)$. In his finite affine model on $\mathbb F_P$, each label has $\lfloor P/(2m)\rfloor$ residues below $P/2$ and the images of distinct inputs are exactly pairwise uniform. Taking large $P$ recovers (1) at half width. [October report, Singer and pullback](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L306-L386) · [Park, template lemma](https://doi.org/10.5281/zenodo.24528338)

In particular the October finite lower bound is

$$
s(A)\ \ge\ \left\lceil\frac{q+1}{m}
  \left\lceil\frac n2-\frac{n(n-1)}{8m}\right\rceil\right\rceil .
$$

Primes in fixed relative intervals let us take $m\sim\beta n$ for any fixed $\beta>0$. The template and integer roundings cost $o(\sqrt n)$. At $\delta=1/2$ the pair estimate gives

$$
f(\beta)=\frac{1/2-1/(8\beta)}{\sqrt\beta},\qquad
f'(\beta)=\frac{3-4\beta}{16\beta^{5/2}}.
$$

At $\beta=3/4$, of the expected $n/2$ retained points, the pair estimate subtracts $n/6+o(n)$. There remain at least $n/3+o(n)$ occupied labels. Multiplication by $b/m\sim2/\sqrt{3n}$ gives $2\sqrt n/(3\sqrt3)$. Bailleul–Riblet's pair penalty was $\binom n2/m$ before the half-window pair probability was used. Optimizing that larger penalty puts $m\sim3n$ and halves the coefficient. [October report, finite bound and optimization](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L89-L112) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181)

## What the two moments can certify

The accepted calculation solves the one-cell moment problem near the usual optimizer. Here is its finite solution at **every load**, so changing $m$ can also be tested. For $n\ge2$ put $w=\delta/m$, $\mu=nw$, $v=(n-1)w$ and $k=1+\lfloor v\rfloor$. Among integer counts in $[0,n]$ with the moments in (1), the least possible occupation probability is

$$
L=\frac{\mu(2k-v)}{k(k+1)}.                                           \tag{2}
$$

For each $r>0$, $1-[2kr-r(r-1)]/[k(k+1)]=(r-k)(r-k-1)/[k(k+1)]\ge0$ by integrality. At $r=0$ the quadratic is zero. Taking expectations gives (2) as a lower bound. Equality is attained by putting masses $\mu(k-v)/k$ and $\mu(v-k+1)/(k+1)$ at $k$ and $k+1$ and the remainder at zero. These have mean $\mu$ and second factorial moment $\mu v$. The two displayed masses are nonnegative and their sum is at most one, since the same lower bound applies to a binomial count with these moments. If $k=n$ the mass at $n+1$ is zero. [Accepted $k=1$ calculation](../NOTES.md#0-the-pair-count-is-optimal-among-two-moment-arguments)

For $\mu$ tending to a positive finite value, $v=\mu+o(1)$ and the largest template has $b/\sqrt n\sim\sqrt{\delta/\mu}$ along Singer moduli. On the layer $k-1\le\mu\le k$ the resulting coefficient is $\sqrt{\delta\mu}(2k-\mu)/[k(k+1)]$. Its square is at most $32\delta k/[27(k+1)^2]$ since

$$
32k^3-27\mu(2k-\mu)^2=(2k-3\mu)^2(8k-3\mu)\ge0.
$$

The bound is continuous at adjacent layer endpoints. For fixed $\delta$, $m=o(n)$ gives $b=o(\sqrt n)$ and $m/n\to\infty$ gives $b\mu=o(\sqrt n)$. Thus all scales are covered. Since $(k+1)^2\ge4k$, the best coefficient is $2\sqrt{2\delta}/(3\sqrt3)$, attained at $\mu=2/3$ and $k=1$. The largest permitted $\delta=1/2$ recovers $c_0$. Shrinking $\delta$ with $n$ cannot help since $b\min(1,n\delta/m)/\sqrt n\le\sqrt{\delta}+1/\sqrt n$.

**Unequal arcs.** The same ceiling applies if one sums optimal one-cell estimates over disjoint label arcs of different lengths. Assume the October report's label property that every equality of circle pair sums between points in the arcs gives the same unordered pair of labels. For $s\ge2$ arcs of lengths $\ell_i>0$, the off-diagonal ordered difference arcs are disjoint up to endpoints by this property. Their lengths sum to $2(s-1)\sum_i\ell_i\le1$. Write $\alpha=(n-1)/n$. Formula (2) and the cubic identity applied at $v=\alpha\mu$ give $L_n(\ell_i)\le[2\sqrt2/(3\sqrt{3\alpha})]\sqrt{n\ell_i}$ for the optimal moment estimate in arc $i$. Cauchy–Schwarz now gives

$$
\frac1{\sqrt n}\sum_i L_n(\ell_i)\le c_0\sqrt{\frac{s}{\alpha(s-1)}}.
$$

For bounded $s$ the count is at most $s$, and for $s\to\infty$ the right side tends to $c_0$. Singer half-window templates attain this asymptotic ceiling. The October report proves the interval packing estimate for the pair-deletion quadratic. Substituting (2) also allows the best integer moment inequality to vary from one arc to the next. [October report, interval-template proposition](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1374-L1440)

At the optimizer the limiting extremal cell law has masses $(5/9,2/9,2/9)$ at $0,1,2$. Any sequence of actual inputs with $s(A)/\sqrt n\to c_0$ must satisfy $\mathbb EG(R)\to0$ at $m\sim3n/4$, by (1) and extraction. Since $r^2\le9G(r)$ for $r\ge3$, the tail then contributes $o(1)$ to both moments, forcing these three masses in the limit. This is a necessary property of an extremal sequence. Whether such real inputs exist remains open. A fixed surplus $\mathbb EG(R)\ge\eta$ on the remaining inputs would add $(\sqrt3/2)\eta$ to the limiting coefficient on those inputs. Accepted refinements already give gains for low energy, high energy, a positive fraction of pairs with light differences, and several structured classes. [Remaining middle-energy conditions](../lower-synthesis/NOTES.md) · [October report, residual occupancy question](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L2027-L2044)

For comparison, granting perfect occupation up to the number of survivors and labels would replace $L$ by $\min(\mu,1)$. At $m\sim3n/4$ this gives the capacity coefficient $1/\sqrt3$. Optimizing $m$ gives $\sqrt\delta$, hence $1/\sqrt2$ at half width. These are upper capacities for the expected one-representative count. Moving from the pair certificate towards either capacity requires information about the fibre law. The October report exhibits integer inputs where the Poisson prediction overestimates occupation at $m=25n$. At the other extreme, the interval of $n$ integers contains the representatives of an entire Singer set of size $(1-o(1))\sqrt n$ by choosing $m\le n$ with $m\sim n$. Its first two moments in (1) are shared by every $n$-point input. [October report, Theorem 10.4](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1599-L1631) · [Singer construction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L318-L349)

Choosing the **best translate** also needs information beyond the number of occupied labels to guarantee a fixed gain. Fix any template of size $b\sim\sqrt m$ and choose a mask of occupied labels by independent Bernoulli sampling of density $d\in(0,1)$. For each translate the number $X$ of occupied labels has mean $db$ and $\mathbb E(X-db)^6=O(b^3)$. In the expansion, centered independence kills every term with an index appearing just once, leaving at most three distinct indices. Markov's inequality and a union bound over $m=O(b^2)$ translates give $\Pr(\max|X-db|>b^{11/12})=O(b^{-1/2})$. The mask density converges in probability to $d$. Thus masks of density $d+o(1)$ exist for which even the best translate gives $db+o(b)$. Taking $d=4/9$ tests the actual density of interest. This argument quantifies the extraction step for arbitrary masks.

## The full-row spacing attempt

Consider $k$ full rows with distinct labels $x$ and offsets $0\le j<L$, with $N=kL$. Equal pair sums in the input must give equal row-label sums and equal offset sums. The accepted proof maps a point to $-d_x+h'(j+a)\bmod m$, with pairwise uniform row starts $d_x$, independent uniform $a\in[0,1)$ and a common randomized spacing $h'$. At spacing near one it gives $s(A)\ge(C_{\rm row}-o(1))\sqrt N$ uniformly as $L\to\infty$, where $C_{\rm row}^2=1331/7776$. This covers arbitrary row labels under the stated coordinate hypothesis. Producing such rows from middle-range energy and popular differences is a separate open implication. [Accepted full rows, task t-206711677e](../lower-middle-energy2/full-rows/NOTES.md) · [Remaining structural implication](../lower-synthesis/NOTES.md#three-ways-to-test-the-remaining-implication)

**Attempt.** Center the spacing at any fixed $h\ge1/2$ and choose the limiting load $\rho=N/m$ freely. Keep the accepted counting inequality (6), which uses one lower bound $\tau$ on the conditional probability that any three separated candidate rows hit. We compute the best coefficient this modification could certify for arbitrary row labels.

It suffices for an obstruction to take $k,L\to\infty$ and fixed $0<\rho<\infty$, so $hL=o(m)$. A row hits a specified half-cell at most once when $h'\ge1/2$. Its probability of a hit is $L/(2m)$ and distinct rows have independent hits conditional on $h',a$. Hence the first two terms of (1) per cell tend to $\rho/2-\rho^2/8$. Loads tending to zero or infinity give zero normalized coefficient by $b\min(1,N/(2m))/\sqrt N$.

Write $w=1/h'$ and randomize it in a shrinking interval about $1/h$, staying within $h'\ge1/2$. As in the accepted proof, keep candidate starts $d_x$ in the common interior $[0,H]$, where $H=(L-1)\inf h'=(h+o(1))L$ with the infimum over the allowed spacings. A candidate hits exactly when $\{a-wd_x\}<w/2$, using offset $\lceil w d_x-a\rceil$. This offset lies in $[0,L-1]$, and all offsets have unwrapped images of magnitude $O(hL)=o(m)$, so only the half-cell at zero is accessible. For the candidate count $K$, pairwise uniform starts give $\mathbb E K\to h\rho$ and $\mathbb E\binom K2\to(h\rho)^2/2$.

If $S$ candidates hit, $G(S)\ge3\binom S3/K$ for $K\ge3$. Among $K$ candidates with $C$ pairs separated by less than $D$, at least $\binom K3-(K-2)C$ triples have all pairs separated. Each contributes at least $\tau$ to the expected number of triples hit. The inequality $3\binom K3/K\ge(2/3)(\binom K2-K/2)$ for $K\ge3$ yields the counting step (6). Its right-hand side before the close-pair correction is nonpositive for $K\le2$. Pairwise uniform starts give $\mathbb EC=O(D/L)$ for $D=o(L)$, and the correction is at most $3\tau\mathbb EC$. Taking the positive part after expectation leaves the following limiting certificate, divided by $\sqrt N$.

$$
B(h,\rho,\tau)=\frac{\rho/2-\rho^2/8+
                 (\tau/3)[h^2\rho^2-h\rho]_+}{\sqrt\rho}.                 \tag{3}
$$

**Admissible triples of starts.** Put $p=1/(2h)$. Fix $j\ge2$ and take row labels $0,\ldots,k-1$ with $k>j$. These obey the coordinate hypothesis, for example using inputs $2Lx+j'$ for row $x$ and offset $j'$. For any pairwise uniform starts preserving the row sums on the circle, $(r-1)+(r+1)=2r$ forces $d_r=d_0+rd\bmod m$ for $d=d_1-d_0$. The pair $d_0,d$ is independent uniform since $d_0,d_1$ is. Restrict $d_0$ to $[0,hL/8]$ and $d$ to $[R,2R]$ for $R=hL/(8j)$. This positive-measure event gives the three starts $d_0,d_0+d,d_0+jd$ in the common interior with no wrap. Their gaps exceed any prescribed $D=o(L)$ eventually.

Conditionally, $d$ is uniform on its interval and independent of $w$. For each $w$ near $1/h$, $wd\bmod1$ approaches the uniform circle law with error at most $2/(wR)$ in probabilities, by counting whole periods. The common shift $a-wd_0$ is uniform independently of $w,d$. Replacing $w/2$ by $p$ changes the three-hit probability by $o(1)$ by the union bound on the three boundary intervals. This argument even allows an arbitrary distribution of spacings supported in the shrinking interval and independent of the starts. Every uniform $\tau$ used in (3) must therefore satisfy

$$
\tau\le T_j(p)=\Pr\{a,a+t,a+jt\bmod1\ \text{all belong to }[0,p)\},
$$

where $a,t$ are independent uniform phases. This test concerns the conditional estimate for each separated triple, so no frequency assumption on these patterns among all row triples is needed.

For fixed $t$, let $g$ range over the three circular gaps of $0,t,jt$. The allowable common shifts have measure $\sum_g[g-(1-p)]_+$, by fitting the complementary arc of length $1-p$ in a gap. For $j=2$, reflection reduces the integral to twice the interval $[0,1/2]$ with gaps $t,t,1-2t$. For $j=3$ the gaps are $t,2t,1-3t$ on $[0,1/3]$ and $3t-1,1-2t,1-t$ on $[1/3,1/2]$. Integrating gives

$$
T_2(p)=p^2/2+2[p-1/2]_+^2,\qquad
T_3(p)=p^2/3+\tfrac32[p-1/3]_+^2\quad(0\le p\le1/2)
$$

with the first formula valid for $0\le p\le1$. Also $T_j(p)\to p^3$ as $j\to\infty$. Conditional on $a\in[0,p)$, the allowed $t$ lie on an arc of length $p$ and $a+jt$ makes $j$ turns per unit length. The integral of its indicator over this arc differs from $p^2$ by at most $2/j$ by discarding two partial periods. Applying these three tests gives the following upper bound $u(h)$ on $\tau$.

| Spacing $h$ | Test | $u(h)$ |
|---|---|---|
| $[1/2,1]$ | $j=2$ | $(4h^2-8h+5)/(8h^2)$ |
| $[1,3/2]$ | $j=3$ | $(4h^2-12h+11)/(24h^2)$ |
| $[3/2,\infty)$ | $j\to\infty$ | $1/(8h^3)$ |

**Optimizing the load.** The zero-surplus branch of (3) is at most $c_0$. On the positive branch replace $\tau$ by $u=u(h)$ and put $A=1/2-hu/3$, $D_0=1/8-h^2u/3$. Each test has $u\le p^2$ by the uniform law of two phases, so $D_0\ge1/24$ and $A>0$. Maximizing $(A-D_0\rho)\sqrt\rho$ even over the entire positive half-line gives squared maximum $4A^3/(27D_0)$ at $\rho=A/(3D_0)$. It is at most $1331/7776$ precisely when

$$
1331D_0-1152A^3\ge0.                                                   \tag{4}
$$

The following exact certificate proves (4) on the three intervals. Substitute the displayed $h$, take $z\ge0$, and multiply the left side by the indicated positive factor. The coefficients are in ascending order in $z$.

| $h$ | Multiplier | Coefficients |
|---|---|---|
| $(1+2z)/(2+2z)$ | $24h^3(2+2z)^6$ | $2456,18824,50304,63728,53152,23232,0$ |
| $(2+3z)/(2+2z)$ | $648h^3(2+2z)^6$ | $0,69696,681120,2085392,2624016,1264344,114424$ |
| $(3+2z)/2$ | $24h^6\,2^6$ | $14303,142344,476748,734976,576336,224128,34368$ |

All coefficients are nonnegative. Equality occurs only at $h=1$. There $u=1/8$, $A=11/24$, $D_0=1/12$, $\rho=11/6$ and the accepted conditional estimate attains $C_{\rm row}$. Thus the common-spacing optimization in (3) is exhausted. The actual distribution of row triples, or a stronger conversion of their hits into occupied cells, could give more information.

## Verification

The universal $c_0$ bound has external Lean proofs. Formula (2) and the spacing obstruction (3)–(4) were first paper proofs with an exact arithmetic checker. Both are now Lean-checked: (2) and its $2/(3\sqrt3)$ ceiling in `ErdosSwarm/Erdos530MomentLayers.lean`, and the test table $u(h)$, the certificate (4) on all three intervals, and the bound $B(h,\rho,\tau)\le C_{\rm row}$ with equality at $h=1,\rho=11/6$ in `ErdosSwarm/Erdos530SpacingObstruction.lean`. The integrals $T_2,T_3$ behind the table remain paper computations. The row lower bound at $h=1$ uses the previously accepted paper proof. The literature comparison used the four offline sources cited above. A wider literature search was unavailable. [October Lean statements](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/Main.lean) · [Park, Lean release](https://doi.org/10.5281/zenodo.24528338)

Run the checker from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-method/check.py
~~~

It independently enumerates the moment minima for 117 finite cases and checks two unequal-width Singer templates at four input sizes. In Park's model with $P=59$, $m=7$ it checks every affine map and every translate of $\{0,1,3\}$ on each of two nine-point inputs. Both inputs give the same first two moments. The exact mean surpluses per label are $194/3481$ for the interval and $150/3481$ for the sparse input. For the row obstruction it integrates the circular gaps at 121 rational widths for each triple pattern. It verifies the three polynomial identities in (4) by seven rational evaluations each after clearing denominators, which certifies all coefficients of each polynomial of degree at most six. [Exact checker](check.py)
