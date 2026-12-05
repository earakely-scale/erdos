# Local occupancy patterns and Gowers norms of random plane images

Let $X\subseteq\{0,\ldots,7\}^r$ have $n$ points. For a prime $p$, write $G=\mathbb F_p^2$, $q=p^2$, and $\rho=n/q$. Reduce the coordinates of $X$ modulo $p$ to obtain $A\subseteq\mathbb F_p^r$. Choose $L:\mathbb F_p^r\to G$ uniformly from all $q^r$ linear maps, put $I=L(A)$, and choose $z\in G$ uniformly and independently of $L$. Write $a=e^{-\rho}$. All averages over finite sets below are normalized.

**Theorem 1 (prescribed cells).** For every $b>0$, integer $m\ge0$, and $\varepsilon>0$, there is a threshold $r_0$ such that the following bounds hold for every $r\ge r_0$, prime $p$, and $X$ satisfying
$$
8^r\le (49r+1)n,\qquad \rho\le b.
$$

1. For every $B\subseteq G$ with $|B|\le m$,
   $$
   \left|\Pr_{L,z}\big[(I+z)\cap B=\varnothing\big]-a^{|B|}\right|<\varepsilon .
   $$
2. For disjoint $E,O\subseteq G$ with $|E|+|O|\le m$, let $R_{E,O}(L)$ be the fraction of shifts $z$ for which $(I+z)\cap E=\varnothing$ and $O\subseteq I+z$. Then
   $$
   \mathbb E_L\left(R_{E,O}(L)-a^{|E|}(1-a)^{|O|}\right)^2<\varepsilon .
   $$

The masks can depend on $r,p,X$ and are prescribed before $L,z$ are drawn. These are absolute errors, including along sequences with $\rho\to0$. Empty products equal one. The empty void mask has probability one, and $R_{\varnothing,\varnothing}(L)=1$ for every map.

**Theorem 2 (Gowers norms).** For every integer $s\ge2$ and $b,\tau,\varepsilon>0$, there is a threshold $r_0$ such that for every $r\ge r_0$ and every eligible $p,X$,
$$
\Pr_L\!\left[\left\|\mathbf1_I-(1-e^{-\rho})\right\|_{U^s(G)}\ge\tau\right]<\varepsilon .
$$
On the event where the norm is below $\tau$, the normalized correlation with every additive phase of degree less than $s$ is below $\tau$ in absolute value. The phase can be chosen after observing the image.

## From source hits to void probabilities

Fix $j\ge1$ and put $k=|B|$, $\theta=k/q$, $\lambda=k\rho$. Let $H_B$ count the source points $x\in A$ with $Lx+z\in B$, counting distinct source points even when their images coincide. The void event is exactly $H_B=0$. The hypotheses give $n\ge 8^r/(49r+1)$ and $p^2\ge n/b$. Both $n$ and $p$ tend to infinity uniformly, so eventually $p>\max(49,j)$ and coordinate reduction is injective on $X$.

For a $j$-subset $T\subseteq A$ of affine rank $d$, choose an affine basis $x_0,\ldots,x_d$ of $T$. The $d$ differences from $x_0$ extend to a vector space basis, so their $L$-images are independent uniform points of $G$. The shift makes $Lx_0+z$ uniform and independent of $L$. Consequently the $d+1$ affine basis images are jointly uniform on $G^{d+1}$. The probability that $L(T)+z\subseteq B$ is at most $\theta^{d+1}$, with equality when $j=d+1$. This counts singular maps with their full weight. The Lean finite containment and absolute moment bounds are `maskProbability_le_rank_pow` and `abs_expect_choose_hitCount_sub_le` in task `t-e47aa64cae`. [Affine mask proof](../../../../ErdosSwarm/Erdos530AffineMask.lean)

Write $N_{j,d}$ for the number of unordered $j$-subsets of $A$ of affine rank $d$. Summing containment probabilities counts $\mathbb E\binom{H_B}{j}$. For $d+1<j$, both the true probability and $\theta^j$ lie in $[0,\theta^{d+1}]$. Thus the absolute difference from $\binom nj\theta^j$ is at most $\sum_{d+1<j}N_{j,d}\theta^{d+1}$. The number of ordered $j$-tuples with a repeated entry is at most $\binom j2 n^{j-1}$, by fixing a pair of equal positions. Hence
$$
\left|\mathbb E\binom{H_B}{j}-\frac{\lambda^j}{j!}\right|
\le \binom j2\frac{(mb)^j}{j!\,n}
  +\sum_{0\le d<j-1}\frac{N_{j,d}}{n^{d+1}}(mb)^{d+1}.                 \tag{1}
$$
For fixed $j,d$ in this sum, `eventually_rankCount_lt` gives $N_{j,d}/n^{d+1}\to0$ uniformly for every eligible $X$ and $p>\max(49,j)$. There are finitely many such $d$. Thus (1) tends to zero uniformly over $p,X,B$ for each fixed $b,m,j$. Order zero is exactly one. For a singleton $B$, each $j$-subset on which $L$ is constant hits $B$ at exactly one shift. The moment is then the mean collision count divided by $q$, as in the Lean theorem `eventually_normalizedMoment_close`. Equation (1) uses its repeated-position estimate for every $k$. [Digit rank counts](../../../../ErdosSwarm/Erdos530DigitRank.lean) · [Fixed-order estimates](../../../../ErdosSwarm/Erdos530DigitMoments.lean)

For an integer $u\ge0$, set $S_h(u)=\sum_{j=0}^h(-1)^j\binom uj$, with $\binom uj=0$ for $j>u$. At $u=0$ this equals one. For $u>0$, Pascal's identity telescopes to $S_h(u)=(-1)^h\binom{u-1}h$. Therefore
$$
\mathbb E S_{2K+1}(H_B)\ \le\ \Pr[H_B=0]\ \le\ \mathbb E S_{2K}(H_B).
$$
On $0\le\lambda\le mb$, the order-$h$ Taylor polynomial of $e^{-\lambda}$ has absolute error at most $(mb)^{h+1}/(h+1)!$. Choose $K\ge1$ so that this is below $\varepsilon/2$ at **both** $h=2K$ and $h=2K+1$. With those orders fixed, take one dimension threshold for which (1) is below $\varepsilon/[2(2K+1)]$ for all $1\le j\le2K+1$. Each binomial sum then differs from its Taylor polynomial by less than $\varepsilon/2$. The two inequalities prove the void assertion. The singleton occupancy theorem uses this same order of truncation and dimension choices in Lean. [Bonferroni bounds](../../../../ErdosSwarm/Erdos530Bonferroni.lean) · [Uniform singleton occupancy](../../../../ErdosSwarm/Erdos530PoissonOccupancy.lean)

## Translations of one image

For fixed $b$, let $\eta_M(r)$ denote the supremum of the absolute void error in Theorem 1 over eligible $p,X$ at dimension $r$ and all masks of at most $M$ cells. We have proved $\eta_M(r)\to0$ for every fixed $M$. Put $C=E\cup O$, $R=R_{E,O}(L)$, and $\alpha=a^{|E|}(1-a)^{|O|}$. For $D_B=\mathbf1_{\{(I+z)\cap B=\varnothing\}}$, the pattern indicator is
$$
D_E\prod_{y\in O}(1-D_{\{y\}})
 = \sum_{S\subseteq O}(-1)^{|S|}D_{E\cup S}.
$$
Since $|E\cup S|=|E|+|S|$, replacing each void probability by its main term gives $\alpha$ by the binomial theorem. It follows that $|\mathbb E_L R-\alpha|\le 2^{|O|}\eta_m(r)$.

Choose two uniform shifts $z,w$ independently, conditional on the **same** $L$. Their simultaneous success probability is $\mathbb E_L R^2$. The relative shift $t=z-w$ is uniform and independent of $(L,z)$. Viewed in $I+z$, the two supports are $C$ and $C+t$. They meet only if $t\in C-C$, which has at most $|C|^2$ elements. For each other $t$, the combined pattern has $2|E|$ empty and $2|O|$ occupied cells. Applying the first-moment expansion to this prescribed pattern gives an error at most $2^{2|O|}\eta_{2m}(r)$ from $\alpha^2$. For an overlapping $t$, the conditional probability and $\alpha^2$ both lie in $[0,1]$. Averaging yields
$$
\left|\mathbb E_L R^2-\alpha^2\right|
  \le 2^{2|O|}\eta_{2m}(r)+\frac{|C|^2}{q}.
$$
Expanding the square and using $\alpha\le1$ now gives
$$
\mathbb E_L(R-\alpha)^2
\le 4^m\eta_{2m}(r)+2^{m+1}\eta_m(r)+\frac{m^2}{q}.                    \tag{2}
$$
Here $1/q\le b(49r+1)/8^r$, proving Theorem 1 with a common threshold. For any prescribed set of at most $m$ cells, the conditional joint occupancy law under a uniform shift therefore approaches the product Bernoulli law of mean $1-a$. Indeed, half the sum of the absolute errors of its at most $2^m$ configurations is the total variation distance. By (2) and Cauchy–Schwarz its expectation tends to zero, hence so does the distance in probability. The supremum over prescribed masks in (2) is outside the expectation over $L$. The general shared-shift question for adaptive lists of order $p$ remains open. [List question and existing bounds](POISSON.md#simultaneous-concentration-for-a-list-of-translated-sidon-templates)

## Centered cube averages and additive phases

Let $v=2^s$, $\Omega=\{0,1\}^s$, $\omega\cdot h=\sum_i\omega_i h_i$ for $h\in G^s$, and let $\mathcal C$ denote complex conjugation. We use
$$
\|g\|_{U^s(G)}^v=\mathbb E_{x,h}\prod_{\omega\in\Omega}
  \mathcal C^{|\omega|}g(x+\omega\cdot h).
$$
This average is nonnegative. For fixed $h_1,\ldots,h_{s-1}$ let $F(x)$ be their cube product. Averaging $F(x)\overline{F(x+h_s)}$ over $x,h_s$ gives $|\mathbb E_x F(x)|^2$.

Take $g=\mathbf1_I-(1-a)=a-\mathbf1_{G\setminus I}$, which is real and has $|g|\le1$. If two distinct indices $\omega,\omega'$ give the same vertex, $(\omega-\omega')\cdot h=0$. The coefficient of at least one direction is $1$ or $-1$, so for independent uniform directions the probability of this equality is $1/q$. The fraction of direction tuples with any repeated vertex is at most $\binom v2/q$. Their cube products have absolute value at most one.

Fix directions with distinct vertices. For $S\subseteq\Omega$ put $B_S=\{\omega\cdot h:\omega\in S\}$. As $x$ ranges uniformly, $x+B_S$ misses $I$ exactly when $B_S$ misses $I-x$. Thus in the expansion of the product the expectation of the vacancy factors indexed by $S$ is a prescribed void probability with shift $z=-x$. Its distance from $a^{|S|}$ is at most $\eta_v(r)$. The main terms sum to $\sum_{S\subseteq\Omega}(-1)^{|S|}a^{v-|S|}a^{|S|}=0$. The absolute error is at most $(1+a)^v\eta_v(r)$. Including the repeated vertices gives the finite bound
$$
0\le\mathbb E_L\|g\|_{U^s(G)}^v
\le 2^v\eta_v(r)+\frac{\binom v2}{q}.                                  \tag{3}
$$
The right side tends uniformly to zero for fixed $b,s$. Markov's inequality divides (3) by $\tau^v$ and proves Theorem 2.

For the phase assertion, let $P:G\to\mathbb R/\mathbb Z$ have all $s$-fold additive differences zero, and set $\phi(x)=e^{2\pi iP(x)}$. This includes ordinary polynomial phases $e^{2\pi i Q(x)/p}$ of total degree less than $s$ over $\mathbb F_p$. Each multiplicative $s$-cube derivative of $\phi$ is one, hence $\|g\overline\phi\|_{U^s}=\|g\|_{U^s}$. For any complex $f$, $|\mathbb E f|\le\|f\|_{U^s}$ follows by induction from $\|f\|_{U^1}=|\mathbb E f|$. Write $\Delta_h f(x)=f(x)\overline{f(x+h)}$. Jensen's inequality, the induction hypothesis, and the cube formula give
$$
|\mathbb E f|^{2^s}
=|\mathbb E_h\mathbb E_x\Delta_h f(x)|^{2^{s-1}}
\le\mathbb E_h|\mathbb E_x\Delta_h f(x)|^{2^{s-1}}
\le\mathbb E_h\|\Delta_h f\|_{U^{s-1}}^{2^{s-1}}=\|f\|_{U^s}^{2^s}.
$$
Applying this to $f=g\overline\phi$ bounds the supremum of the absolute correlations over all such phases by the same random norm.

## Exact vacancies and full translates in a union of parabolas

Let $F$ be a field of order $Q$. Choose a function $b:F\to F$ and put $I_b=\bigcup_m G(m,b(m))$, where $G(m,c)$ is the graph of $x\mapsto x^2+mx+c$. For a prescribed mask $B\subseteq F^2$, its forbidden intercepts at slope $m$ are $V_m(B)=\{y-x^2-mx:(x,y)\in B\}$. Each $b(m)$ can be chosen independently from the complement of $V_m(B)$, so
$$
\#\{b:I_b\cap B=\varnothing\}=\prod_{m\in F}(Q-|V_m(B)|).
$$
Also, $G(m,c)\subseteq I_b$ exactly when $c=b(m)$. For $c\ne b(m)$ the selected graph at slope $m$ is disjoint from $G(m,c)$, and each other slope covers just one of its $Q$ abscissas. These two identities hold for every common profile $f(x)$ in place of $x^2$. [Lean proof](../../../../ErdosSwarm/Erdos530ParabolaUnion.lean)

Write $T_d=G(0,d)$. At $z=(a,h)$, expansion gives $z+T_d=G(-2a,a^2+h+d)$. For each $a$ and allowed offset $d\in D$, exactly one height $h=b(-2a)-a^2-d$ retains the whole graph. Distinct offsets give distinct heights, so precisely $Q|D|$ of the $Q^2$ common shifts have a full member. This count holds in every characteristic. In odd characteristic each translated template is Sidon, as in the parabolic extraction of the October report. The sets $I_b$ here are specified by their intercept functions. The adaptive-list question for uniform linear images of a fixed digit sample remains open. [Graph slices](../../../../ErdosSwarm/Erdos530ParabolaSlice.lean) · [Vertical templates](../../../../ErdosSwarm/Erdos530SquareStrip.lean) · [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794)

Lean checks both counts and the individual shift criterion. Over $\mathbb F_3$, direct enumeration of the 27 intercept functions gives 8 misses for $\{(0,0)\}$, 2 for $\{(0,0),(1,1)\}$, and 1 for $\{(0,0),(0,1)\}$. The checker tests every mask and intercept function in fields of orders 2, 3 and 4. At order 5 it tests 383 masks and all 3,125 intercept functions. It checks all offset sets by translating the parabola points directly in each field. [Root-import examples](CheckParabolaUnion.lean) · [Exact enumeration](check_parabola_union.py)

One can choose the intercepts so that all bounded patterns have Bernoulli frequencies, every affine line has density $1-e^{-1}+o(1)$, and every fixed centered Gowers norm tends to zero. The same sets have a full translated parabola at every shift when all vertical offsets are available. [Proof and ternary checks](PARABOLA_PATTERNS.md)

## Exact finite checks

Run from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_local_patterns.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_parabola_union.py
./scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckAffineMask.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckParabolaUnion.lean
~~~

The local-pattern checker uses integers and rational numbers. In $\mathbb F_3^2$ take the six points with nonnegative representatives $x+y\le2$. It enumerates all 81 matrices and all nine translations per matrix. The zero matrix gives a one-cell image, the 32 rank-one matrices give three cells each, and the 48 invertible matrices give six each. For two four-cell targets it gives the following probabilities that the indicated source shape lands entirely in the target.

| Target | Collinear triple | Affinely independent triple | Unit parallelogram |
| --- | ---: | ---: | ---: |
| $\{0,1\}^2$ | $4/81$ | $64/729$ | $36/729$ |
| Horizontal line plus $(0,1)$ | $10/81$ | $64/729$ | $40/729$ |

The parallelogram column also follows by dividing the target's additive energy by $9^3$, since three independent vertex labels determine the fourth. The checker verifies both Bonferroni signs, including orders above six, and compares inclusion–exclusion to direct membership for all $3^9=19{,}683$ empty, occupied, or unspecified labellings. [Exact checker](check_local_patterns.py)

For $E=\{(0,0)\}$ and $O=\{(1,0),(0,1)\}$, the numbers of matrices with $0,1,2,3$ successful shifts are $25,18,30,8$. The resulting $\mathbb E R=34/243$ and $\mathbb E R^2=70/2187$ have $\mathbb E R^2-(\mathbb E R)^2=734/59049$. A separate count combines the shifted masks for each relative shift. In lexicographic order on $\{0,1,2\}^2$, the joint-success counts over $(L,z)$ are $102,0,0,0,12,42,0,42,12$. Seven relative shifts give overlapping supports. The sum of the nine counts is $210$, giving the same second moment after division by $81\cdot9^2$.

For cube orders two and three the checker compares every coefficient in the formal center $u$ of $\prod_\omega(u-\mathbf1_{G\setminus I}(x+\omega\cdot h))$ to the corresponding sum of void counts. It retains the multiplicities of coincident vertices in the product. In the ternary plane 33 of 81 direction pairs give a repeated vertex, as do all 729 direction triples. It also checks eight distinct vertices with directions $(1,0),(2,0),(0,1)$ over $\mathbb F_5$, on all 625 matrices and 25 shifts.

Theorems 1 and 2 and the phase conclusion are proved on paper. The linked Lean modules certify the inputs to (1) and the singleton occupancy theorem. The enumerations check the finite identities on the specified examples.

The October sidon-palomar report uses the uniform plane projection and averages over translates in Proposition 7.2. It contains the earliest full asymptotic proof of the $2/(3\sqrt3)$ Sidon lower coefficient found in the offline sources. Bailleul–Riblet prove $1/(3\sqrt3)$ by compression, Park independently obtains $2/(3\sqrt3)$ by affine occupancy, and Phal–Gemini give an upper coefficient strictly below one. Literature comparison here is limited to the offline collection. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L819) · [Attribution record](../../CITATIONS.md) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
