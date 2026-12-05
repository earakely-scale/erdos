# Mean occupancy of plane projections of dense digit boxes

**Theorem 1.** Let $D=\{0,\ldots,7\}$, let $X\subseteq D^r$ have size $n\ge 8^r/(49r+1)$, and put $q=p^2$ for a prime $p$. Reduce the coordinates modulo $p$ and choose a linear map $L:\mathbb F_p^r\to\mathbb F_p^2$ uniformly from all $q^r$ maps. Write $J=|L(X)|$. For every fixed $0<a\le b<\infty$,
$$
 \frac{\mathbb E J}{q}=1-\exp(-n/q)+o(1)
 \qquad(r\to\infty),
$$
uniformly over $X$ and $p$ with $a\le n/q\le b$. In particular, if $n/p^2\to\lambda\in(0,\infty)$ then the mean occupied fraction tends to $1-e^{-\lambda}$.

Lean proves Theorem 1 for $0\le n/q\le b$ with any fixed $b>0$. Its sequence form allows the dimensions, primes and samples to vary and includes $\lambda=0$. [Lean proof](../../../../ErdosSwarm/Erdos530PoissonOccupancy.lean)

**Theorem 2.** In all sufficiently large dimensions $r$, every largest squared-norm level of $D^r$, encoded in base 16, contains a Sidon subset $S$ with
$$
 |S|>\frac{63}{100}\sqrt{N}.
$$
Here $N$ counts the union of the encoded level and the two progressions $\{0,\ldots,H\}$ and $H\{0,\ldots,H\}$ for $H=4^r$. Lean proves Theorem 2 with one dimension threshold for every maximizing level, including ties. The Sidon subset lies inside the encoded level itself. [Lean proof](../../../../ErdosSwarm/Erdos530AugmentedDigitLevel.lean) · [Root-import checks](CheckPoissonDigitLevel.lean)

## 1. Counting tuples whose affine span contains an extra point

Write $\rho=n/q$. Throughout the range $a\le\rho\le b$, both $n$ and $p\ge\sqrt{n/b}$ tend to infinity uniformly. Fix a tuple length $k\ge1$ and take $p>\max(49,k)$. Coordinate reduction is then injective on $D^r$.

Call an ordered $k$-tuple of rows **good** if, for every $i$, its $r$ columns include both $e_i$ and $7e_i$ in $D^k$. Evaluation at the $e_i$ columns reads off the coefficients of any linear combination of the rows. This gives linear independence, hence affine independence. If the combination belongs to the reduced box, the least residue $h_i$ of its $i$th coefficient lies in $D$. Evaluation at the $7e_i$ column gives $7h_i\bmod p\in D$. Since $7h_i\le49<p$, we have $7h_i\le7$, so $h_i\in\{0,1\}$. For an affine combination the number of ones is congruent to $1$ modulo $p$ and lies between $0$ and $k<p$. Exactly one coefficient is $1$. Thus the affine span of a good tuple meets the full box precisely in its rows.

Call a tuple exceptional if it omits at least one required column. After transposing the matrix of rows, each of the $r$ columns has $8^k-1$ choices when a prescribed column is forbidden. The union bound over the $2k$ required columns gives at most $2k(8^k-1)^r$ exceptional tuples in the full box, including repeated rows. In $X^k$ the count is therefore at most $n^k\eta_k(r)$, where
$$
 \eta_k(r)=2k(49r+1)^k(1-8^{-k})^r.
$$
Indeed $8^r/n\le49r+1$, and $\eta_k(r)\to0$ for fixed $k$. The companion Lean results in task `t-334ec5d806` include `Erdos530DigitTuple.affineSpan_inter_box_eq` and `exceptional_fraction_le`.

For $j\ge1$ let $A_{j,d}$ count the ordered $j$-tuples of **distinct** points of $X$ whose affine span over $\mathbb F_p$ has dimension $d$. Take $p>\max(49,j)$. If $d<j-1$, choose $d+1$ basis positions, in increasing order. At least one other row lies in their span and differs from every basis row. The ordered basis is therefore exceptional. A $d$-dimensional affine space $P$ meets the box in at most $8^d$ points. Indeed, the coordinate map on its direction space has rank $d$, so some $d$ coordinates give an injective projection on $P$. Each of the remaining $j-d-1$ positions has at most $8^d$ choices, even allowing repetitions for this upper bound. Summing over choices of positions gives
$$
 A_{j,d}\le \binom{j}{d+1}8^{d(j-d-1)}n^{d+1}\eta_{d+1}(r)
            =o(n^{d+1}).                                                   \tag{1}
$$
This includes collinear tuples ($d=1$). For $j>1$ there are no distinct tuples of rank $0$. The affine-space cap is the accepted `card_filter_affineSubspace_le` of task `t-ec692fff25`. [Lean affine box bound](../../../../ErdosSwarm/Erdos530BoxSpan.lean)

Lean proves the unordered form of (1). Let $B_{j,d}$ count the $j$-element subsets of the reduced sample of affine rank $d$, and let $E_{d+1}(X)$ be the exceptional ordered tuples in $X^{d+1}$. For $d+1<j$ and $p>\max(49,j)$, the bound is
$$
 B_{j,d}\le |E_{d+1}(X)|\,(8^d)^{j-d-1}.
$$
Choose an ordered affine basis from each counted subset. Its span contains a further digit point, so the basis belongs to $E_{d+1}(X)$. The set of the $j-d-1$ remaining points determines the subset once the basis is fixed. For each fixed $j,d$ and $\varepsilon>0$, Lean gives one threshold in $r$ for which $B_{j,d}<\varepsilon n^{d+1}$ holds for every such prime and every $X$ with $8^r\le (49r+1)n$. The four digits $0,1,2,3$ in one coordinate over $\mathbb F_{53}$ give four rank-one triples and zero rank-zero triples. [Lean finite and uniform bounds](../../../../ErdosSwarm/Erdos530DigitRank.lean) · [Root-import example](CheckDigitRank.lean)

## 2. Collision moments and mean occupancy

Let $C_j(L)$ count the unordered $j$-element subsets of $X$ on which $L$ is constant. A tuple of affine rank $d$ collides exactly when $L$ vanishes on the span of its differences from its first point. Complete a basis of this direction space to a basis of $\mathbb F_p^r$. The images of the first $d$ basis vectors must be zero, and the other $r-d$ images are arbitrary. Thus exactly $q^{r-d}$ maps give a collision, with probability $q^{-d}$. In particular the zero map and every rank-deficient map have their full weight. By (1) a dependent rank stratum contributes $A_{j,d}q^{-d}=o(n)$ ordered collisions in expectation, since $n^{d+1}q^{-d}=n\rho^d$.

Write $(n)_j$ for the number of ordered distinct $j$-tuples. Giving them all the rank-$j-1$ probability first and correcting the lower ranks yields the exact identity
$$
 \frac{\mathbb E C_j}{q}
 =\frac{(n)_j}{j!\,q^j}
 +\frac1{j!}\sum_{d=0}^{j-2} A_{j,d}\bigl(q^{-d-1}-q^{-j}\bigr).          \tag{2}
$$
The sum is empty for $j=1$. The factor $j!$ counts the orderings of each subset. Lean proves the single-set probability $q^{-d}$ and (2) for every $j\ge1$, using the unordered subset counts $B_{j,d}=A_{j,d}/j!$ and $\binom nj=(n)_j/j!$. The proof applies in any ambient dimension when the target and the type of linear maps are finite. [Lean collision count and rank correction](../../../../ErdosSwarm/Erdos530RankMoments.lean)

At most $\binom j2 n^{j-1}$ tuples in $X^j$ have a repeated pair of positions. Using this bound, (1), and $1/n\le(49r+1)/8^r$ gives
$$
 \left|\frac{\mathbb E C_j}{q}-\frac{\rho^j}{j!}\right|
 \le R_j(r,b):=\frac1{j!}\left[
   \binom j2 b^j\frac{49r+1}{8^r}+
   \sum_{d=0}^{j-2}\binom{j}{d+1}8^{d(j-d-1)}b^{d+1}\eta_{d+1}(r)
 \right].                                                                  \tag{3}
$$
Every fixed-order error tends to zero uniformly. The collision probability increases by a factor $q$ each time the affine rank drops by one, which is why (1) counts each rank separately.

Lean proves the uniform fixed-order conclusion of (3) using unordered subsets. For every $j\ge1$ and every prime $p>7$ it gives the finite estimate
$$
 \left|\frac{\mathbb E C_j}{q}-\frac{\rho^j}{j!}\right|
 \le \frac{\binom j2\rho^{j-1}}{j!\,q}
       +\sum_{d<j-1}\frac{B_{j,d}}{q^{d+1}}.
$$
The first term bounds the tuples with a repeated pair. Each summand bounds the excess from one dependent rank in (2). For fixed $b,\varepsilon>0$, one dimension threshold makes the error less than $\varepsilon$ for all primes and all samples satisfying the density hypothesis and $\rho\le b$. Indeed, $n$ grows uniformly and $q\ge n/b$, so the prime eventually exceeds $\max(49,j)$ as required in §1. This also covers sequences with $\rho\to0$. The four points $(i,i)$ for $0\le i\le3$ over $\mathbb F_{53}$ have normalized triple mean $4/2809^2$. [Lean fixed-order estimates](../../../../ErdosSwarm/Erdos530DigitMoments.lean) · [Root-import checks](CheckDigitMoments.lean)

Let $P_h(z)=\sum_{j=1}^h(-1)^{j+1}z^j/j!$. A fibre of size $s$ contributes $\binom{s}{j}$ to $C_j$. For $s\ge1$ the alternating sum through order $h$ is $1-(-1)^h\binom{s-1}{h}$, with binomial coefficients zero above the top index. Empty fibres contribute zero. Summing these even lower and odd upper bounds for the occupied-cell indicator, taking expectations and using (3) gives, for every fixed $m\ge1$ and all sufficiently large $r$,
$$
 P_{2m}(\rho)-\sum_{j=1}^{2m}R_j(r,b)
 \ \le\ \frac{\mathbb E J}{q}\ \le\
 P_{2m+1}(\rho)+\sum_{j=1}^{2m+1}R_j(r,b).                                \tag{4}
$$
Taylor's remainder gives $|P_h(\rho)-(1-e^{-\rho})|\le b^{h+1}/(h+1)!$ on $[a,b]$. Choose $m$ to make both Taylor remainders small, then $r$ to control the finitely many errors in (4). This proves Theorem 1.

Lean checks the finite Bonferroni step in (4). For any map $f$ on a finite set $X$, subtracting the alternating sum of $C_j(f)$ through order $h$ from $|f(X)|$ gives $(-1)^h\sum_{y\in f(X)}\binom{|X\cap f^{-1}(y)|-1}{h}$. Averaging over all linear maps gives an even lower bound and an odd upper bound in terms of the exact collision means. Both become equalities at orders $h\ge |X|$. For the six-point ternary example in §4, Lean checks that the fourth-order sum, the mean image size and the third-order sum are $380/81$, $385/81$ and $395/81$, respectively. [Lean Bonferroni bounds](../../../../ErdosSwarm/Erdos530Bonferroni.lean) · [Root-import example](CheckBonferroni.lean)

For the uniform limit, the Lean proof bounds the absolute value of each exponential series term by $b^j/j!$ on $[0,b]$. This summable majorant gives even and odd truncations whose errors are each less than $\varepsilon/2$ on the whole interval. With those orders fixed, (3) gives a single $R$ such that for $r\ge R$ each alternating sum of collision means differs from its polynomial by less than $\varepsilon/2$. Applying both sides of (4) yields the claimed error. The root-import examples also realize $n=p^2$ in arbitrarily large dimensions using Bertrand’s postulate, giving mean occupied fraction tending to $1-e^{-1}$. [Lean uniform estimate and sequence limit](../../../../ErdosSwarm/Erdos530PoissonOccupancy.lean) · [Root-import examples](CheckPoissonOccupancy.lean)

### Affine images in a prescribed target set

Let $W$ have $q$ elements and fix $B\subseteq W$ of density $s=|B|/q$. Choose a uniform linear map $L$ and an independent uniform $z\in W$, and put $A(x)=Lx+z$. For a nonempty source set $T$ of affine rank $d$, a linear map constant on $T$ has exactly one shift that sends all of $T$ to zero. The rank count in (2) therefore gives probability $q^{-(d+1)}$ for this zero assignment. Each realizable assignment has the same number of affine maps as the zero assignment, by translation in the group of maps. If $|T|=d+1$, counting all maps shows that all $q^{|T|}$ assignments occur. Consequently $\Pr[A(T)\subseteq B]=s^{|T|}$ for an affinely independent $T$. In general, asking the $d+1$ members of an affine basis to land in $B$ gives the upper bound $s^{d+1}$. For a singleton $B$ this bound is exact at every rank. [Lean proof](../../../../ErdosSwarm/Erdos530AffineMask.lean) · [Root-import checks](CheckAffineMask.lean)

For $X$ of size $n$, let $H$ count its source points sent to $B$, including multiplicities at each cell. Each $j$-subset of $X$ contributes once to $\binom Hj$ if all its points land in $B$. The full-rank terms agree with the independent prediction. For every lower rank $d$, both the true containment probability and the prediction $s^j$ lie in $[0,s^{d+1}]$. This gives the Lean-checked bound for every $j\ge1$,
$$
\left|\mathbb E\binom Hj-\binom nj s^j\right|
\le\sum_{d<j-1}B_{j,d}\,s^{d+1}.
$$

The two signs already occur for four-cell targets in $\mathbb F_3^2$. For the source $\{(0,0),(1,0),(2,0)\}$, the images are $z,z+u,z+2u$, where $u,z$ are independent uniform plane points. With $B=\{0,1\}^2$, only $u=0$ works, giving probability $4/81$. With $B=\{(0,0),(1,0),(2,0),(0,1)\}$, six more choices of $(u,z)$ traverse the horizontal line, giving $10/81$. An independent source triple has probability $64/729$ for either target. The exact checker enumerates every affine map, every source subset and every target subset for source planes over $\mathbb F_2$ and $\mathbb F_3$ and target dimensions zero through two. [Exact enumeration](check_affine_mask.py)

For a prescribed set $B$ of bounded size, the void probability is $e^{-|B|\rho}+o(1)$ uniformly for $\rho\le b$. For each prescribed empty and occupied pattern of bounded size, the fraction of shifts realizing it converges in mean square over $L$ to its independent Bernoulli probability. The normalized Gowers $U^s$ norm of the centered indicator of $L(X)$ tends to zero in probability for every fixed $s\ge2$. [Paper proof and exact checks](LOCAL_PATTERNS.md)

### A second moment from one extra coordinate

For finite samples $A,B$ in an $F$-vector space $V$, take a uniform linear map $L$ into a finite $F$-vector space $W$ of size $q$. Write $J_A=|L(A)|$ and $J_B=|L(B)|$, using the same $L$ for both. Form $T=(\{0\}\times A)\cup(\{1\}\times B)$ in $F\times V$. For a uniform linear map on this larger space the exact mean is
$$
\mathbb E J_T = \mathbb E J_A + \mathbb E J_B - \frac{\mathbb E[J_AJ_B]}q .
$$
Indeed, each lifted map has the unique form $(t,v)\mapsto L(v)+t w$. For fixed $L$, each pair in $L(A)\times L(B)$ contributes to the intersection $L(A)\cap(w+L(B))$ at exactly one shift $w$. Summing over all $w$ gives $J_AJ_B$. For $A=B$ this yields $\mathbb E[(1-J_A/q)^2]=1-\mathbb E[J_T]/q$. Lean proves the mixed identity and its specialization to eight-digit samples with a zero or one prefix, including empty and overlapping samples. [Lean proof](../../../../ErdosSwarm/Erdos530TaggedProjection.lean) · [Root-import examples](CheckTaggedProjection.lean)

The Poisson mean estimate holds for every fixed positive integer $C$ under $8^r\le C(49r+1)n$. In the exceptional-tuple bound, replacing $49r+1$ by $C(49r+1)$ multiplies $\eta_k(r)$ by the constant $C^k$. Under the original density condition, the two copies of $X$ have $2n$ points in dimension $r+1$ and satisfy $8^{r+1}\le 4(49(r+1)+1)(2n)$. The extended estimate therefore applies to both $X$ and the tagged sample, at ratios $\rho$ and $2\rho$. [Lean fixed-multiplier estimate](../../../../ErdosSwarm/Erdos530PoissonOccupancy.lean)

Write $U=1-J/q$ and $a=e^{-\rho}$. The two mean estimates give $\mathbb E U=a+o(1)$ and $\mathbb E U^2=a^2+o(1)$ uniformly for $0\le\rho\le b$. If both errors have absolute value below $\eta$, expanding the square gives $\mathbb E[(U-a)^2]<3\eta$ since $0\le a\le1$. For every $b,\varepsilon,\delta>0$ a single dimension threshold therefore makes both the mean-square error and the fraction of maps with $|U-a|\ge\delta$ smaller than $\varepsilon$. The latter fraction times $\delta^2$ is at most the mean-square error. In the ternary six-point example, direct enumeration gives $\mathbb E U^2=1648/6561=1-(4913/729)/9$. [Lean concentration theorem](../../../../ErdosSwarm/Erdos530ProjectionConcentration.lean) · [Root-import checks and ternary computation](CheckProjectionConcentration.lean)

## 3. A Sidon subset inside every largest level

Write $B$ for the integers $\sum_{i=0}^{r-1}v_i16^i$ with $v\in D^r$ and $\sum_i v_i^2=t$, where $t$ maximizes the level size. The encoding is injective. There are $8^r$ vectors and at most $49r+1$ levels, so every maximizing $t$ gives $n=|B|\ge8^r/(49r+1)$. In an integer pair sum each coordinate sum is at most $14$. Uniqueness of base-16 expansion shows that equal pair sums in $B$ give equal coordinate sums. Decoding and reducing modulo $p>7$ therefore gives an injective map onto a digit set $X$ preserving all source pair-sum equalities. These are the digit model and largest-level estimates of task `t-d5df2636e5`. [Lean digit-level results](../../../../ErdosSwarm/Erdos530DigitLevel.lean)

Let $s(B)$ be the largest Sidon subset size in $B$, allowing repeated summands in the Sidon condition. For each $L$ and odd $p$, partition the plane into the $p$ curves $y=u^2+c$ with horizontal coordinate $u$. One curve contains at least $J/p$ image points. On each curve a pair sum determines the sum of its horizontal coordinates and the sum of their squares, hence their product since $2$ is invertible. The sum and product determine the unordered pair with multiplicity, so the curve is Sidon. Choose one preimage in $B$ of each selected point. Equal sums in $B$ give equal image sums, and the chosen representatives are unique, so these preimages are Sidon. Averaging $p\,s(B)\ge J$ gives $s(B)/\sqrt n\ge x\,\mathbb E J/q$ for $x=p/\sqrt n$. This is the extraction used in the October sidon-palomar report, where the pair count gives the box coefficient $\sqrt{8/27}$. [October report, Proposition 7.2 and its box corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L820) · [Lean plane-map extraction](../../../../ErdosSwarm/Erdos530PrimeField.lean)

For every sufficiently large real $y$, `Erdos30.eventually_exists_prime_457_div_500` supplies a prime with $(457/500)y<p\le y$. Take $y=(15/16)\sqrt n$. Since
$$
 (457/500)(15/16)-17/20=11/1600>0,
$$
we can take $17/20\le x\le15/16$, with $p>49$ eventually, uniformly in the level. [Lean prime interval theorem](../../../../ErdosSwarm/Erdos30FactorialPrimeInterval.lean)

Now $\rho=x^{-2}\in[(16/15)^2,(20/17)^2]$. The sixth-order lower bound in (4) gives
$$
 \frac{s(B)}{\sqrt n}\ge F_6(x)-x\sum_{j=1}^6 R_j\bigl(r,(20/17)^2\bigr),
 \qquad F_6(x)=xP_6(x^{-2})=\sum_{j=1}^6\frac{(-1)^{j+1}x^{1-2j}}{j!}.     \tag{5}
$$

**Closed-interval certificate.** Set $u=x^{-2}$ and $E_4(u)=1-u+u^2/2-u^3/6+u^4/24$. Differentiation and completion of squares give
$$
 F_6''(x)=\frac{2}{x^3}\left((1-2u)E_4(u)-\frac{u^5}{120}\right),
 \qquad E_4(u)=(1-u/2)^2+\frac{u^2((u-2)^2+2)}{24}.
$$
Here $u>1$, so $F_6''(x)<0$ throughout the interval. A concave function is bounded below by the smaller endpoint value. The exact endpoint margins are

| $x$ | $F_6(x)-127/200$ |
|---|---:|
| $17/20$ | $39119601339481/61689413353739400$ |
| $15/16$ | $4986599921467/3113912109375000$ |

Both are positive, giving $F_6(x)>127/200=63/100+1/200$ on the full closed interval. Take $r$ large enough that the error in (5) is at most $1/400$. This is uniform since $x\le15/16$. It follows that $s(B)/\sqrt n>253/400$.

Lean proves the strict $127/200$ inequality on this entire interval. In the variable $y=1/x$, the polynomial $G(y)=P_6(y^2)-(127/200)y$ has second derivative $2((1-2y^2)E_4(y^2)-y^{10}/120)$. The sum of squares above gives concavity for $y\ge1$, so positivity at $16/15$ and $20/17$ gives $G(y)>0$ throughout the reciprocal interval. The root-import examples check the two endpoint margins in the table, the prime-window slack, and the squared augmentation margin below. [Lean interval theorem](../../../../ErdosSwarm/Erdos530BonferroniInterval.lean) · [Exact Lean examples](CheckBonferroniInterval.lean)

Lean also proves the image bound used in (5). For all sufficiently large $r$, every sample with $8^r\le(49r+1)n$ and every prime in the closed window satisfy $\mathbb E J>(253/400)p\sqrt n$. The sixth-order sum of normalized collision means differs from $P_6(\rho)$ by less than $1/400$, and the even Bonferroni inequality bounds that sum by $\mathbb E J/p^2$. Since $x\le15/16$, scaling this error by $x$ costs at most $1/400$. At least one plane map therefore has more than $(253/400)p\sqrt n$ occupied cells. The root-import example supplies such a prime and map for every sufficiently large full box. [Lean prime-window bound](../../../../ErdosSwarm/Erdos530PrimeWindowOccupancy.lean) · [Root-import examples](CheckPrimeWindowOccupancy.lean)

The two progressions meet exactly at $0$ and $H$, so together they add at most $2H$ points to $B$. The accepted `card_ratio_augmentedDigitLevel_of_max` (task `t-02aeb34582`) gives
$$
 1\le N/n\le1+2(49r+1)2^{-r}.
$$
Take $r$ also large enough that $N/n\le257/256$. Then
$$
 \left(\frac{253}{400}\right)^2
 -\left(\frac{63}{100}\right)^2\frac{257}{256}
 =\frac{4111}{2560000}>0.
$$
Consequently $s(B)>(63/100)\sqrt N$. The chosen representatives all lie in $B$, and every estimate used the same lower bound on $n$ for every maximizing $t$. The Lean theorem `eventually_exists_sidon_subset_of_max_digitLevel_63_div_100` combines the prime-window projection, the parabola extraction and this squared comparison. The root-import example applies it to a level supplied by `exists_max_digitLevel`. [Lean Theorem 2](../../../../ErdosSwarm/Erdos530AugmentedDigitLevel.lean) · [Maximizing-level example](CheckPoissonDigitLevel.lean)

### Keeping several points in a projection fibre

Let $A$ be a finite subset of an additive abelian group and $L$ an additive map. Write $D=((A-A)\setminus\{0\})\cap\ker L$, counting each difference once. For every Sidon set $S\subseteq A$, let $s_y$ count its points above $y$. Then
$$
2(|S|-|L(S)|)\ \le\ \sum_{y\in L(S)}s_y(s_y-1)\ \le\ |D|.
$$
Each ordered pair of distinct points in a fibre has a difference in $D$. Equality $a-b=c-d$ gives $a+d=c+b$, and the Sidon condition forces $(a,b)=(c,d)$ because $a\ne b$. This uses the equal-pair-sum condition with repeated summands. The other inequality follows from $2(k-1)\le k(k-1)$ for every positive fibre size $k$. [Lean proof](../../../../ErdosSwarm/Erdos530KernelDifferences.lean)

For a target set $T$, put $H=|L(A)\cap T|$ and let $M$ be the largest size of a Sidon subset of $A\cap L^{-1}(T)$. The bound gives $M\le H+\lfloor |D|/2\rfloor$. If $L$ is uniform among all linear maps to a finite vector space $W$, each nonzero difference has probability $1/|W|$ of lying in its kernel. By linearity of expectation,
$$
\mathbb E|D|=\frac{|(A-A)\setminus\{0\}|}{|W|},\qquad
\mathbb E\max(0,M-H)\le\frac{|(A-A)\setminus\{0\}|}{2|W|}.
$$
The template may depend on $L$. The upper bound counts differences in the additive group containing the Sidon set. Applying it in another model requires that model to reflect pair-sum equalities on the source. The uniform collision count is the one used in the October 2026 modular separation argument. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794)

For $A=\mathbb F_3^2$ and $L(x,y)=x$, the set $\{(0,0),(0,1),(1,0)\}$ attains both inequalities with $|D|=2$. Across all 81 endomorphisms of the plane, $|D|$ takes values $0,2,8$ with multiplicities $48,32,1$, giving mean $8/9$. Lean checks these counts. [Root-import checks](CheckKernelDifferences.lean)

An independent enumeration over $\mathbb F_2$ and $\mathbb F_3$ checks every source subset, every endomorphism and the true maximum for every target intersection with the image. On the full ternary plane, maximizing the excess over $T$ for each map gives a mean of $34/81$, below the bound $4/9$. Run `python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_kernel_differences.py` from the repository root. [Exact enumeration](check_kernel_differences.py)

### Variance of weighted kernel collisions

Let $D$ be a finite set of nonzero source vectors with real weights $w_d$. For a uniform linear map $L$ to a space of order $q$, put $C(L)=\sum_{d\in D\cap\ker L}w_d$. On each source line $U$ through zero, let $s_U=\sum_{d\in D\cap U}w_d$. Then
$$
\mathbb E C=\frac{\sum_{d\in D}w_d}{q},\qquad
\operatorname{Var} C=\frac{q-1}{q^2}\sum_{U:D\cap U\ne\varnothing}s_U^2.
$$
The mean uses the single-difference probability from the October 2026 sidon-palomar report. Two nonzero vectors on the same line have identical kernel indicators. For vectors on distinct lines, the probability that both map to zero is $q^{-2}$, so the two indicators have zero covariance. Summing over ordered vector pairs gives the stated sum of squares. If each line meets $D$ in at most $m$ points, Cauchy–Schwarz bounds the variance by $m(q-1)q^{-2}\sum_{d\in D}w_d^2$. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794) · [Lean proof](../../../../ErdosSwarm/Erdos530KernelVariance.lean)

For $D=(A-A)\setminus\{0\}$, weight $d$ by the number of ordered pairs $(a,b)\in A^2$ with $a-b=d$. Then $C(L)$ counts all ordered pairs of distinct points of $A$ with equal images and has mean $|A|(|A|-1)/q$. Signed weights can cancel on a line. For example, in $\mathbb F_3^2$ put weights $2,-1,3,1,-2$ at $(1,0),(2,0),(0,1),(0,2),(1,1)$ respectively. The three line totals are $1,4,-2$. The nine scalar maps have mean $1$ and variance $14/3$. The 81 plane maps have mean $1/3$ and variance $56/27$. Lean checks these finite moments by direct enumeration. The independent checker also compares the joint kernel indicators for every pair of nonzero vectors. [Root-import checks](CheckKernelVariance.lean) · [Exact enumeration](check_kernel_variance.py)

### How many points a random parabola retains

Fix the image $I\subseteq\mathbb F_p^2$. For any profile $f:\mathbb F_p\to\mathbb F_p$, choose a slope $m$ and intercept $b$ independently and uniformly. Let $H$ count the points of $I$ on $y=f(x)+mx+b$, and let $j_x$ count the points above $x$. Then
$$
\mathbb E H=\frac{|I|}{p},\qquad
\operatorname{Var}(H)=\frac1{p^2}\sum_x j_x(p-j_x)\le\frac p4.
$$
At each $x$, the graph hits $I$ with probability $j_x/p$. At two distinct abscissas, specifying both heights determines exactly one slope and intercept. The hit indicators are therefore pairwise independent, so their variances add. Each contributes at most $1/4$. Lean proves both formulas over every finite field. [Lean proof](../../../../ErdosSwarm/Erdos530ParabolaSlice.lean)

For $f(x)=x^2$ and odd $p$, the slope and intercept terms cancel when comparing two pair sums with equal first coordinate. The quadratic Sidon argument above applies to every choice of $(m,b)$. If $I$ is the image of a source set under a map preserving equal pair sums, Lean gives a Sidon subset of the source mapping bijectively onto this particular slice, of size exactly $H$. On the six-point ternary triangle, two parabolas retain one point, five retain two and two retain three, giving mean $2$ and variance $4/9$. The checker enumerates all $512$ plane subsets and $27$ profiles over $\mathbb F_3$. [Root-import calculations](CheckParabolaSlice.lean) · [Exact enumeration](check_parabola_slice.py)

### Variance for a translated Sidon template

Let $I$ be any subset of a finite abelian group $G$ of order $v$, and let $T$ be a strict Sidon set of size $t$. Write $i=|I|$, $\alpha=i/v$, and let $D$ consist of the nonzero group elements missing from $T-T$. For a uniform translation $z\in G$, set $H(z)=|I\cap(z+T)|$. The October report uses the mean of this count for a parabola. The variance formula below also applies to Singer difference sets of the kind used by Bailleul–Riblet. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794) · [Bailleul–Riblet, Singer covering](https://arxiv.org/abs/2605.03181)

Let $r_I(d)=|I\cap(d+I)|$. Lean proves the exact identities
$$
\mathbb E H=t\alpha,\qquad
\operatorname{Var} H=(t-1)\alpha(1-\alpha)+|D|\alpha^2-
  \frac{1}{v}\sum_{d\in D}r_I(d).
$$
Every pair in $I\times T$ gives one shift, so $\sum_z H(z)=it$. In $\sum_z H(z)^2$ the diagonal contributes $it$. An ordered pair of distinct image points contributes once when its difference occurs in $T-T$, since a nonzero difference of a strict Sidon set has a unique ordered representation. The off-diagonal contribution is therefore $i(i-1)-\sum_{d\in D}r_I(d)$. Dividing by $v$, subtracting $(t\alpha)^2$, and using $|D|=v-1-t(t-1)$ gives the variance. [Lean proof](../../../../ErdosSwarm/Erdos530SidonTranslate.lean)

The complementary image has hit count $t-H(z)$ and the same variance. Dropping its nonnegative correction sum and the one for $I$ gives
$$
\operatorname{Var} H\le (t-1)\alpha(1-\alpha)
       +|D|\min\{\alpha^2,(1-\alpha)^2\}.
$$
For a perfect difference set the variance is exactly $(t-1)\alpha(1-\alpha)$. At $v=t^2$ we have $|D|=t-1$, giving $\operatorname{Var} H\le (t-1)\min\{\alpha,1-\alpha\}\le(t-1)/2$. Equality in the last bound occurs for $I=T=\{0,1\}$ in $\mathbb Z/4\mathbb Z$, whose four hit counts are $2,1,0,1$. The estimate holds for each $I,T$, so a template may be chosen after observing the projected image and before drawing the uniform translation. [Root-import examples](CheckSidonTranslate.lean) · [Exact enumeration](check_sidon_translate.py)

### Probability of exceeding the bound on a largest digit level

Choose all three parameters $(L,m,b)$ uniformly from the $p^{2r+2}$ possibilities, including the zero map and every map of deficient rank. Conditional on $L$, the mean of $H/p$ is $J/p^2$ and its variance is at most $1/(4p)$. Expanding around the conditional mean gives, for every real center $c$,
$$
 \mathbb E[(H/p-c)^2]\le \frac{1}{4p}+\mathbb E[(J/p^2-c)^2].
$$
Take $c=1-e^{-n/p^2}$. For every $B,\delta,\varepsilon>0$ there is one dimension threshold above which both $\mathbb E[(H/p-c)^2]$ and $\Pr(|H/p-c|\ge\delta)$ are less than $\varepsilon$ for every $X$ and prime $p$ with $8^r\le(49r+1)n$ and $n/p^2\le B$. These two conditions force $p$ to grow uniformly, and the squared error of the occupied fraction tends to zero by §2. [Lean concentration theorem](../../../../ErdosSwarm/Erdos530ParabolaConcentration.lean)

For every maximizing level $t$ and every prime in the closed window $[(17/20)\sqrt n,(15/16)\sqrt n]$, we have $n/p^2\le2$. The normalized mean $\mathbb E J/p^2$ is eventually within $1/2000$ of $c$. With probability greater than $1-\varepsilon$, $H/p$ is also within $1/2000$ of $c$. On this event, the prime-window lower bound and $p\le\sqrt n$ give
$$
 H>\mathbb E J/p-p/1000>(1263/2000)\sqrt n.
$$
Since $N/n\le257/256$ and $(1263/2000)^2-(63/100)^2(257/256)=21879/64000000>0$, this exceeds $(63/100)\sqrt N$. The integer representatives project bijectively onto the sampled slice after reading their base-16 digits. Thus the probability bound counts triples with a Sidon subset inside the level itself, with one dimension threshold for all tied maximizers. [Lean digit-level theorem](../../../../ErdosSwarm/Erdos530AugmentedDigitLevel.lean) · [Root-import examples](CheckParabolaConcentration.lean)

### The maximum in the full integer preimage

For a digit sample $X\subseteq\{0,\ldots,7\}^r$, write $n=|X|$, $e(x)=\sum_{i=0}^{r-1}16^i x_i\in\mathbb Z$ and $A=X\bmod p$. For each triple $(L,m,b)$, let $T$ be the graph $y=x^2+mx+b$, let $H=|L(A)\cap T|$, and form the full preimage $Q=\{e(x):x\in X,\ L(x\bmod p)\in T\}$. Let $M$ be the maximum of $|S|$ over every strict Sidon subset $S\subseteq Q$, with repeated summands included in the Sidon condition.

**Finite comparison.** For every prime $p>14$ and every triple, with $D=((A-A)\setminus\{0\})\cap\ker L$,
$$
0\le M-H\le |D|/2,\qquad
\mathbb E[M-H]\le\frac{15^r-1}{2p^2}.
$$
Each coordinate of a two-row sum lies in $[0,14]$. Base-16 encoding introduces no carry, and reduction modulo $p$ distinguishes all fifteen possible sums. Thus the integer and modular models have the same pair-sum equalities and the same Sidon maximum on every row subset. The occupied graph points form a Sidon set, so choosing one source representative of each gives $H\le M$. The fibre bound above applies to every Sidon subset of the same preimage. The coordinate differences lie in $[-7,7]$, giving at most $15^r-1$ distinct nonzero differences. Each is killed with probability $1/p^2$ over all plane maps. Averaging over the independent slope and intercept gives the displayed mean. [Lean proof](../../../../ErdosSwarm/Erdos530ParabolaPreimage.lean) · [October report, Proposition 7.2 and box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L819)

**Uniform concentration.** Fix $B,\varepsilon,\delta>0$. There is one $R$ such that for every $r\ge R$, every $X$ satisfying $8^r\le(49r+1)n$, and every prime with $n/p^2\le B$, each variable
$$
Z=\frac{M-H}{p}\quad\text{or}\quad
Z=\frac Mp-\bigl(1-e^{-n/p^2}\bigr)
$$
satisfies $\mathbb E|Z|<\varepsilon$ and $\Pr(|Z|\ge\delta)<\varepsilon$. Indeed, $B(49r+1)(25/32)^r\to0$. Eventually $(25/4)^r\le8^r/(B(49r+1))\le p^2$, uniformly in $X,p$. Dividing the finite bound by $p$ then gives
$$
\mathbb E\left|\frac{M-H}{p}\right|\le\frac{15^r}{2p^3}\le\tfrac12(24/25)^r.
$$
The mean-square estimate for $H/p$ in the previous section gives a mean absolute error bound by Cauchy–Schwarz. The triangle inequality transfers it to $M/p$, and Markov's inequality bounds both deviation probabilities. The sampling denominator is $p^{2r+2}$ throughout. [Lean theorem and quantifier checks](CheckParabolaPreimage.lean)

For any finite field of size $q$, the same comparison holds for a finite source $A$ in a vector space and a uniform linear map to the field plane. The target $T(L)$ may be chosen after seeing $L$, provided $L(A)\cap T(L)$ is Sidon. Then $\mathbb E|(M-H)/q|\le |(A-A)\setminus\{0\}|/(2q^3)$. Along any family with $|(A-A)\setminus\{0\}|=o(q^3)$ the normalized excess tends to zero in mean absolute value and in probability. For the parent problem, the digit result describes the best lift of one uniformly sampled graph. A bound on the best graph across all triples, on Sidon subsets spanning several graphs, or on arbitrary integer hosts would require further estimates. [Lean finite-field limit](../../../../ErdosSwarm/Erdos530ParabolaPreimage.lean)

### Simultaneous concentration for a list of translated Sidon templates

Choose a uniform linear map $L:\mathbb F_p^r\to\mathbb F_p^2$. After observing $L$, choose any list of $K$ strict Sidon sets $T_j(L)$ of size $p$. Draw one independent uniform $z\in\mathbb F_p^2$ and translate every template by that same $z$. Write $J=|L(A)|$, $D_L=((A-A)\setminus\{0\})\cap\ker L$, and $H_j=|L(A)\cap(z+T_j(L))|$. Let $M_j$ be the largest size of an integer Sidon subset of $\{e(x):x\in X,\ L(x\bmod p)\in z+T_j(L)\}$. The experiment has $p^{2r+2}$ equally likely outcomes, including every map of deficient rank.

For $p>14$, any real center $c$, and $\eta>0$, Lean proves
$$
\Pr_{L,z}\!\left(\exists j:\left|M_j/p-c\right|\ge 3\eta\right)
\le \frac{K(p-1)}{2p^2\eta^2}
  +\Pr_L\!\left(\left|J/p^2-c\right|\ge\eta\right)
  +\Pr_L\!\left(\frac{|D_L|}{2p}\ge\eta\right),
\qquad
\Pr_L\!\left(\frac{|D_L|}{2p}\ge\eta\right)\le\frac{15^r-1}{2p^3\eta}.
$$
Conditional on $L$, each $H_j/p$ has mean $J/p^2$ and variance at most $(p-1)/(2p^2)$. Chebyshev's inequality and a union bound over $j$ give the first term. For every $j$ and $z$, the same kernel gives $0\le M_j-H_j\le |D_L|/2$. The triangle inequality then costs one image event and one kernel event for the entire list. The kernel estimate follows from Markov's inequality and the probability $1/p^2$ that a given nonzero difference is killed. [Lean proof](../../../../ErdosSwarm/Erdos530TemplateConcentration.lean) · [October report, Proposition 7.2 and box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L819)

Take $c=1-e^{-n/p^2}$. For every envelope $k(p)/p\to0$ and every $B,\delta,\varepsilon>0$, there is one $R$ such that the probability of any deviation of at least $\delta$ is less than $\varepsilon$ for all $r\ge R$, $8^r\le(49r+1)n$, $n/p^2\le B$, and $K\le k(p)$. Indeed, set $\eta=\delta/3$. The translation term is at most $k(p)/(2p\eta^2)$, the image probability tends to zero by the projection concentration theorem, and the kernel probability is eventually at most $(24/25)^r/(2\eta)$. The empty list has bad probability zero. An index chosen after seeing both $L$ and $z$, including an index attaining the largest $M_j$ in a nonempty list, obeys the same probability bound. The conclusion concerns the full integer preimages of this list in the dense digit model. [Root-import checks of the thresholds, counts and selector](CheckTemplateConcentration.lean)

For a uniform $n$-subset of a fixed digit parent of size $M$ with $n/M\to0$, the conclusion extends to lists of $O(p)$ templates for a fraction $1-o(1)$ of the fixed samples, under the same dimension and upper density conditions. The list can depend on the sample and the map before the common shift. [Paper proof, finite bound and exact checks](TYPICAL_SAMPLES.md)

### A fixed image with exact shared-shift probability

Let $F$ be a finite field of odd characteristic and order $q\ge5$. Write $Q=\{u^2:u\in F\}$, including zero. Take $I=F\times Q$ and the vertical translates $T_d=\{(u,u^2+d):u\in F\}$ of the Sidon parabola. Every $T_d$ has $q$ points and $|I|=q(q+1)/2$, since each nonzero square has two roots. For any set $D\subseteq F$ of distinct offsets and **one** uniform shift $z\in F^2$, Lean proves
$$
 \Pr_z\!\left(\exists d\in D,\;
 \left|\frac{|I\cap(z+T_d)|}{q}-\frac{|I|}{q^2}\right|\ge\frac14\right)=\frac{|D|}{q}.
$$
The graph and its strict Sidon property are the ones used in the October report's modular projection. [Lean proof](../../../../ErdosSwarm/Erdos530SquareStrip.lean) · [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L794)

Put $b=z_2+d$ and $H=|I\cap(z+T_d)|$. The horizontal shift can be arbitrary, since membership in $I$ depends only on the ordinate. At $b=0$ all $q$ points hit. At $b\ne0$, the equation $v^2=u^2+b$ has exactly $q-1$ ordered solutions. Each choice $t=v-u\ne0$ determines $v+u=b/t$ and hence both coordinates. Each hit contributes two solutions except when $u^2=-b$, when it contributes one. Thus $2H=q-1+|\{u:u^2=-b\}|$, giving $H=(q-1)/2$ or $(q+1)/2$. These counts are within $1/q$ of the density after normalization. The full hit deviates by $(q-1)/(2q)$. At tolerance $1/4$ the exceptional shifts are precisely those with $z_2=-d$, and distinct offsets give disjoint sets of $q$ shifts. [Root-import calculations](CheckSquareStrip.lean)

Consequently a deviation bound uniform over fixed plane images can tend to zero for every such family only when $|D|/q\to0$. With all $q$ offsets, choosing $d=-z_2$ after the shift selects a full parabola every time. Whether the joint failure probability over a uniform digit projection $L$ and one shift tends to zero for every fixed eligible sample sequence at list size proportional to $p$ remains open. Over $\mathbb F_7$ the hits at $b=0,\ldots,6$ are $7,3,3,4,3,4,4$. The offsets $0,2,5$ give 21 exceptional shifts out of 49. Over $\mathbb F_{17}$ a single offset has $8,9,17$ hits on $136,136,17$ shifts respectively. Direct enumeration over five prime fields verified the union count for all 141,472 offset subsets. [Exact intersection checker](check_square_strip.py)

For a prescribed projection of a dense digit sample, the same $K/p$ probability holds for the largest strict Sidon subsets of the full integer preimages, with deviation measured from $1-e^{-n/p^2}$. A translated parabola gains one extra integer representative exactly when it meets a doubled cell. [Construction, proof and finite checks](PRESCRIBED_PROJECTION.md)

For a uniform projection and $0<a\le n/p^2\le b$, every affine square strip simultaneously leaves at least $a/(4(1+a))-o_{\mathbb P}(1)$ of all plane cells occupied outside it. The proof uses the collision variances for scalar and plane projections of the same digit sample. [Proof and exact enumeration](UNIFORM_SQUARE_STRIP.md)

### Worst shared-shift probability for a fixed image

Let $u$ be the largest single-template failure probability in a nonempty translation-closed family in a finite abelian group of order $v$. The test may depend on the shifted template and the fixed image. If $B$ is the bad-shift set of a template attaining $u$, then $|B|=uv$. For each $z$, exactly $(v-|B|)^K$ ordered offset tuples have $z\notin\bigcup_j(a_j+B)$. Thus some tuple covers at least $1-(1-u)^K$ of the group. Translating the maximizing template by $-a_j$ makes its bad-shift set $a_j+B$. The union bound gives the other inequality, so the largest failure probability of a length-$K$ list lies between $1-(1-u)^K$ and $\min(1,Ku)$. Single-translate intersection averaging also appears in the October report's pullback lemma. [Lean proof](../../../../ErdosSwarm/Erdos530TranslateCovering.lean) · [October report, Singer extraction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L305-L321)

For $I=\{0,1,3\}\subset\mathbb Z/7\mathbb Z$, take all singleton templates and the failure test $|H-3/7|\ge1/2$. The single-template failure probability is $3/7$. Repeated entries give three bad shifts and distinct entries give five. Among all 49 ordered pairs the maximum covered fraction is $5/7$ and the mean uncovered fraction is $16/49$. [Root-import enumeration](CheckTranslateCovering.lean)

## 4. Exact finite checks and scope

From the repository root, run the exact checker, build and audit the Lean proofs, and check the examples for both theorems.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_poisson.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_affine_mask.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_local_patterns.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_parabola_slice.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_sidon_translate.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_kernel_variance.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_square_strip.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_prescribed_projection.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_uniform_square_strip.py
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check_parabola_preimage.py
./scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckPoissonOccupancy.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckRankMoments.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckAffineMask.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckTaggedProjection.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckProjectionConcentration.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckBonferroniInterval.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckPrimeWindowOccupancy.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckParabolaSlice.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckSidonTranslate.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckKernelVariance.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckSquareStrip.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckTemplateConcentration.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckTranslateCovering.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckParabolaConcentration.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckParabolaPreimage.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckPoissonDigitLevel.lean
~~~

Take the six points $(u,v)$ with nonnegative representatives $u+v\le2$ in $\mathbb F_3^2$. The checker applies every one of the 81 matrices to the points and tests each of the 63 nonempty subsets for equal images. A separate determinant computation gives the affine dimension of each subset and verifies its predicted number of collisions. Of the 20 triples, three are collinear. The totals at orders one through six are $486,135,44,15,6,1$. Direct image counts give one map occupying one cell, 32 occupying three and 48 occupying six. Their mean is $385/81$, also the alternating sum of the six totals divided by 81. The checker verifies both Bonferroni inequalities for each individual map. [Exact checker](check_poisson.py)

The Lean example independently counts the 44 triple collisions over the 81 maps. Substituting their mean $44/81$ into (2), whose left side is $44/729$, gives three rank-one triples and seventeen rank-two triples. [Root-import examples](CheckRankMoments.lean)

For the six-point triangle, the $729$ triples give $H=0,1,2,3$ with counts $84,237,306,102$. At center $1/2$, the two mean-square errors for $H/p$ and $J/p^2$ are $739/8748$ and $769/26244$. Their difference, $362/6561$, is the average conditional variance of $H/p$. The checker chooses one base-16 integer per point of each slice and checks every unordered integer pair sum, including repeated summands. [Exact enumeration](check_parabola_slice.py) · [Lean calculations](CheckParabolaConcentration.lean)

At $p=17$, the six rows $(i,j)$ with $i,j\ge0$ and $i+j\le2$ give the following histogram. For each of the 64 possible integer preimages, the checker finds its maximum by testing all its subsets, including all doubled pair sums. It then enumerates the $17^6$ triples and checks $0\le 2(M-H)\le|D|$ on each.

| $M-H$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Number of triples | 24,094,304 | 42,432 | 816 | 17 |

The mean excess is $2595/1419857$. All gains of one or two occur for maps of rank one. For example, $L(i,j)=(i,0)$ and $y=x^2-x$ retain the integers $\{0,1,16,17,32\}$, with $H=2$ and $M=4$. The 17 gains of three occur for the zero map with intercept zero. [Exhaustive integer-subset search](check_parabola_preimage.py) · [Lean checks of both maps](CheckParabolaPreimage.lean)

On the same six rows, take $T_0=\{(u,u^2)\}$ and take $T_1(L)=\{(u^2,u)\}$ for invertible $L$, or $\{(u,-u^2)\}$ for singular $L$. For each matrix, the checker forms both full integer preimages at every shared shift and obtains both maxima from the exhaustive subset search. The table counts which maxima reach size two. [Exact joint enumeration](check_parabola_preimage.py)

| Rank of $L$ | Neither | First only | Second only | Both |
|---|---:|---:|---:|---:|
| 0 | 256 | 16 | 16 | 1 |
| 1 | 1,312,320 | 88,752 | 88,752 | 8,352 |
| 2 | 20,754,828 | 910,788 | 910,788 | 62,700 |
| All | 22,067,404 | 999,556 | 999,556 | 71,053 |

For those same six points, direct enumeration gives $\mathbb E[J^2]=2017/81$. Applying every one of the $729$ two-by-three matrices to the twelve points with binary prefixes gives mean image size $4913/729$. For the overlapping triangle $\{(0,0),(1,0),(0,1)\}$ and line $\{(0,0),(1,0),(2,0)\}$ the tagged mean is $3361/729$. In that example the common-map product moment is $617/81$, while the product of the two means is $5425/729$. [Exact enumeration](check_poisson.py) · [Lean calculations](CheckTaggedProjection.lean)

For a finite example inside the prime window, take the $8\times6\times3$ digit box over $\mathbb F_{11}$. It has $n=144$, so $p/\sqrt n=11/12$. Counting all $11^6$ plane maps gives mean image size $154295641/1771561$, above the threshold $8349/100$. The checker groups matrix rows up to nonzero scalar multiples, which preserve image size. Lean independently counts 100 image points for $(i,j,k)\mapsto(i+k,j+5k)$. [Exact mean calculation](check_poisson.py) · [Lean map and image count](CheckPrimeWindowOccupancy.lean)

As an independent check on the closed interval, put $x=(1-t)(17/20)+t(15/16)$ for $0\le t\le1$. The checker expands $x^{11}(F_6(x)-127/200)$ in the basis $\binom{11}{k}t^k(1-t)^{11-k}$. These weights are nonnegative and sum to one. The least of the twelve rational coefficients is $39119601339481/368640000000000000>0$. The same run checks the prime-window slack and the squared margin after augmentation. [Exact interval calculation](check_poisson.py)

For arbitrary integer sets, Bailleul–Riblet proved the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the available offline sources is the 3 October 2026 sidon-palomar report. Park independently obtained that coefficient. Phal–Gemini give an upper bound on the size guaranteed for arbitrary sets. The $63/100$ lower bound here uses the density of the digit level in the full box. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
