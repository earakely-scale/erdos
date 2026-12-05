# Sidon subsets from triple collisions in finite-field projections

Every sufficiently large $n$-point set with an injective sum-preserving map into $\{0,\ldots,7\}^r$ has a Sidon subset of size at least $(25655/47097)\sqrt n$, uniformly in $r$. If the digit vectors have the same integer squared norm, the lower bound improves to $(6671/12105)\sqrt n$, uniformly in the dimension and the level. Lean checks both results using the finite projection bound (1) for additive commutative monoids and the triple-span caps of 64 and 16. For every sufficiently large dimension, Lean also proves that each largest digit level contains a Sidon subset of size strictly greater than $(11/20)\sqrt N$, where $N$ counts the level together with the two adjoined progressions. These coefficients exceed $\sqrt{8/27}$, the coefficient obtained for box models by counting pair collisions in the October 2026 sidon-palomar report. The improvement comes from counting how many additional points can join a triple in a projection fibre. [October report, Proposition 7.2 and box-model corollary](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L763-L820) · [Middle-energy note, §6](../../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

For the largest digit levels, counting collisions of each fixed affine rank gives a Poisson limit for mean occupancy. The companion Lean proof uses the first six collision counts to increase the strict coefficient to $63/100$, with $N$ still counting both adjoined progressions. [Mean occupancy and the augmented-level bound](POISSON.md) · [Lean Theorem 2](../../../../ErdosSwarm/Erdos530AugmentedDigitLevel.lean)

## 1. A finite projection bound

Write $s(A)$ for the largest cardinality of a Sidon subset of $A$. Here equal pair sums in a Sidon set determine the same unordered pair, including repeated summands. A map on $A$ preserves sums if every equality $a+b=c+d$ with $a,b,c,d\in A$ implies the same equality for the images.

**Theorem.** Let $A$ be an $n$-point subset of an additive commutative semigroup, with $n\ge3$. Suppose it has an injective sum-preserving map onto a set $X\subseteq\mathbb F_p^d$, where $p$ is an odd prime. If the affine span of every three distinct points of $X$ contains at most $M$ points of $X$, then
$$
 p\,s(A)\ \ge\
 n-\frac{\binom n2}{p^2}
 +\frac{3\binom n3}{p^4\bigl(M+(n-3)/p^2\bigr)}.                    \tag{1}
$$

**Proof.** Choose a uniformly random linear map $L:\mathbb F_p^d\to\mathbb F_p^2$, including maps of every rank. Write $J=|L(X)|$. For every $L$, one of the $p$ vertical translates of the parabola $y=x^2$ meets $L(X)$ in at least $J/p$ points because the translates partition the plane. Each translate is Sidon. Indeed, equality of two pair sums gives both the sum and the sum of squares of the two first coordinates, hence their product since $2$ is invertible. These data determine the unordered roots of a monic quadratic. Choose one preimage in $A$ for each selected image. Equal sums of preimages give equal image sums, and the representative of each selected image is unique. Thus $p\,s(A)\ge J$ for every $L$. This is the parabola extraction in the October report. Its finite form is Lean-checked as §4's plane-map lemma. [October report, proof of Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L775-L794) · [Lean plane-map lemma](../../../../ErdosSwarm/Erdos530PrimeField.lean)

Let $P,T,Q$ count unordered pairs, triples and quadruples of distinct points of $X$, respectively, whose images all agree. Set $U=J-n+P$. A nonempty fibre of size $k$ contributes
$$
 u_k=1-k+\binom k2=\binom{k-1}{2},\qquad t_k=\binom k3,\qquad q_k=\binom k4
$$
to $U,T,Q$. An empty fibre contributes zero to all three. The identities $k u_k=3t_k$ and $k t_k=3t_k+4q_k$ give
$$
 u_k(3t_k+4q_k)=3t_k^2.
$$
Summing the square roots of this identity over the fibres and applying Cauchy–Schwarz gives $U(3T+4Q)\ge3T^2$, including when $T=0$. Apply Cauchy–Schwarz again, now over $L$, to get
$$
 (\mathbb E U)(3\mathbb E T+4\mathbb E Q)
 \ \ge\ \bigl(\mathbb E\sqrt{U(3T+4Q)}\bigr)^2
 \ \ge\ 3(\mathbb E T)^2.                                            \tag{2}
$$

Lean checks the identity for $U$, the single-profile inequality, and the bound $3(\mathbb E T)^2\le(\mathbb E U)(3\mathbb E T+4\mathbb E Q)$ for uniform finite averages. [Lean fibre inequalities](../../../../ErdosSwarm/Erdos530OccupancyMoments.lean)

The images of any independent vectors are independent and uniform in $\mathbb F_p^2$, by completing them to a basis. A given pair therefore collides with probability $p^{-2}$. A given triple $D$ collides precisely when $L$ vanishes on the direction space of its affine span. Its collision probability $w_D$ is $p^{-2}$ for a collinear triple and $p^{-4}$ otherwise. In particular
$$
 \mathbb E P=\binom n2/p^2,\qquad
 \mathbb E T=\sum_D w_D\ge\binom n3/p^4>0.                            \tag{3}
$$

Let $m_D=|X\cap\operatorname{aff}(D)|$. Conditional on the collision of $D$, the $m_D-3$ other points in its span have the same image. For a point outside the span, its difference from a fixed point of $D$ is independent of the direction space, so its conditional probability of joining the fibre is $p^{-2}$. This argument uses only the marginal probability for each additional point. Counting each colliding quadruple by its four triples now gives
$$
 4\mathbb E Q
 =\sum_D w_D\left(m_D-3+\frac{n-m_D}{p^2}\right)
 \le \mathbb E T\left(M-3+\frac{n-3}{p^2}\right).                    \tag{4}
$$
Equations (2)–(4) imply $\mathbb E U\ge3\mathbb E T/(M+(n-3)/p^2)$. Substituting this in $p\,s(A)\ge\mathbb E J=n-\mathbb E P+\mathbb E U$ proves (1).

Lean checks equations (3) and (4) for a uniform linear map when the target and the space of maps are finite. The target has $q$ points, with $q=p^2$ for the plane. The proof sums the collision probability of each unordered triple, splits its remaining points according to affine-span membership, and counts each quadruple four times. [Lean mean collision counts](../../../../ErdosSwarm/Erdos530ProjectionMoments.lean) · [Monochromatic subset counts](../../../../ErdosSwarm/Erdos530Monochromatic.lean) · [Conditional projection counts](../../../../ErdosSwarm/Erdos530ConditionalProjection.lean)

The Lean theorem `ErdosSwarm.Erdos530TripleSpan.exists_sidon_subset_of_triple_span_bound` proves (1) by producing a single Sidon subset $S$ of $A$ with the stated lower bound on $p|S|$. Its source is an additive commutative monoid, as required by the repository’s `IsSidon` predicate. The map is injective on $A$ and carries equal pair sums on $A$ to equal pair sums in the model. The cap $M$ can be real. A triple exists because $n\ge 3$, and its span contains its three points, so $M\ge 3$. The proof uses the positive triple mean in (3) to cancel it from the fourth-moment inequality, then selects a projection attaining at least the mean image size. [Lean finite Sidon bound](../../../../ErdosSwarm/Erdos530TripleSpan.lean)

For the plane $z=0$ in $\mathbb F_3^3$ together with $(0,0,1)$, the identity map gives $n=10$. Every triple spans an affine space of dimension at most two, containing at most $3^2=9$ points. Taking $M=9$ gives $M+(n-3)/p^2=88/9>0$. Equation (1) gives $3|S|\ge 10-45/9+360/(81\cdot 88/9)=60/11$. The root-import example verifies the span cap and this specialization. [Lean ten-point example](CheckTripleSpan.lean)

**Comparison with heavy fibres.** The October report studies a uniform scalar affine character on $X=\{(x,x^2):x\in I\}\subseteq\mathbb F_q^2$. With $n=|I|$, the identically zero character puts all $n$ points in the zero fibre. Every other character has at most two zeros on the parabola. For $n\ge3$, every three distinct points span the whole plane, so $m_D=n$ for each triple $D$ in (4). The conditional number of additional points can thus grow with $n$ even though the values at three distinct points are independent. The bounded triple spans in the applications below give the uniform control on the fourth moment. [October report, “Triple independence does not control heavy fibers”](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1541-L1596)

## 2. The box and its squared-norm levels

**Box bound.** Suppose $A$ has an injective sum-preserving map into $\{0,\ldots,7\}^r$ with integer coordinate sums. Reducing coordinates modulo any prime $p>7$ preserves injectivity and sum preservation. If $W$ is the affine span of a triple, its dimension $k$ is one or two. The coordinate functionals on its direction space have rank $k$. Projecting onto $k$ independent coordinates is injective on $W$, and the image of the box uses at most $8^k$ values on these coordinates. Thus $M=64$ works for every subset and every dimension. Lean checks modular injectivity and the intersection bound. More generally, `ErdosSwarm.Erdos530BoxSpan.card_filter_affineSubspace_le` proves that a $d$-dimensional affine subspace over any field contains at most $b^d$ points of $X$ if each coordinate takes at most $b$ values on $X$, for $b\ge 1$. The theorem `spanCount_le_sq_of_coord_card` gives $b^2$ for triples, including collinear triples. Over a prime field, `spanCount_le_64_of_digit_box` gives 64 whenever every coordinate has least residue below eight. [Modular box criterion](../../../../ErdosSwarm/Erdos530BoxModel.lean) · [Lean intersection bounds](../../../../ErdosSwarm/Erdos530BoxSpan.lean)

**Level bound.** Suppose in addition that the integer digit vectors lie on a common level of $\sum_i x_i^2$. A real line meets this sphere in at most two points, by the positive quadratic leading coefficient of the squared norm along the line. For three distinct digit vectors $a,b,c$, some two-by-two minor of $(b-a,c-a)$ is consequently a nonzero integer. Its absolute value is at most $2\cdot7^2=98$. At every prime $p>98$ this minor survives, so the reduction of the level has no three collinear points. In the plane spanned by a triple, choose a nonconstant coordinate. Each of its at most eight digit values cuts the plane in a line, and each such line contains at most two points of the level. Hence $M=16$ works, uniformly in the dimension and the level. The Lean theorems `not_collinear_of_digit_level` and `spanCount_le_16_of_digit_level` take the squared norm of the least residues in the natural numbers. The slicing lemma `spanCount_le_two_mul_of_no_collinear` applies over any field when each coordinate takes at most $b$ values and no three points are collinear. It gives $2b$ for every triple span. [Lean level bounds](../../../../ErdosSwarm/Erdos530LevelSpan.lean)

### Typical affine spans in dense subsets of the box

Let $D=\{0,\ldots,7\}$ and take $k\ge1$ ordered rows from $X\subseteq D^r$, with replacement. Write $e_i$ for the $i$th unit word in $D^k$. If the coordinate columns of the rows include both $e_i$ and $7e_i$ for every $i$, the rows are affinely independent over $\mathbb F_p$ for every prime $p>\max(49,k)$. Their affine span meets the entire box $D^r$ exactly in those $k$ rows. To see this, write a point of the span with affine coefficients $w_i$. The two columns read off $w_i$ and $7w_i$. The unit columns give linear independence. If the point belongs to the box, the least residue of $w_i$ is at most seven. Its product with seven is at most $49<p$ and is itself a digit, so $w_i$ is zero or one. The number of ones is congruent to one modulo $p$ and is at most $k<p$. Thus exactly one row has coefficient one. [Lean affine-span characterization](../../../../ErdosSwarm/Erdos530DigitTuple.lean)

There are exactly $(8^k-1)^r$ ordered tuples in the full box missing a prescribed column word, since each of the $r$ columns independently takes one of the other $8^k-1$ values. The union bound over the $2k$ required words applies to every $X$. If $8^r\le M|X|$, the fraction of exceptional tuples in $X^k$ is at most
$$
2k\,M^k(1-8^{-k})^r.
$$
For $M=Cr^m+b$ with fixed $k,C,m,b$, the exponential factor makes this bound tend to zero. Lean checks both the finite bound and its limit. Every maximizing squared-norm level satisfies the size hypothesis with $M=49r+1$, so a single dimension threshold works for all ties. At $p=53$, the root-import examples check a line meeting the box in exactly its two defining rows and a second line containing an extra digit. The two-point sample on the first line has four ordered pairs, with exactly its two diagonals exceptional. [Lean counting and density bounds](../../../../ErdosSwarm/Erdos530DigitTuple.lean) · [Root-import examples](CheckDigitTuple.lean)

## 3. The constants on a fixed prime interval

Put $x=p/\sqrt n$. Dividing (1) by $p\sqrt n$ gives
$$
 \frac{s(A)}{\sqrt n}\ge
 \frac1x-\frac{1-1/n}{2x^3}
 +\frac{(1-1/n)(1-2/n)}{2x^3(Mx^2+1-3/n)}.
$$
If $Mx^2\ge2$, this is at least
$$
 F_M(x)=\frac1x-\frac1{2x^3}+\frac{1}{2x^3(Mx^2+1)}
       =\frac1x-\frac{M}{2x(Mx^2+1)}.                                \tag{5}
$$
Indeed, the numerator of the positive term is at least $1-3/n\ge0$. Replacing its last denominator factor by $Mx^2+1$ gives a lower bound whose difference from (5) is $(1-3/(Mx^2+1))/(2nx^3)\ge0$.

The accepted Lean theorem for Erdős #30 supplies, for all sufficiently large real $y$, a prime $(457/500)y<p\le y$. Taking $y=(9/7)\sqrt n$ gives $a\le x\le b$ with $a=7/6$ and $b=9/7$, since $(457/500)(9/7)-7/6=89/10500>0$. This choice gives $p>98$ eventually and is uniform in the model. [Lean prime interval theorem](../../../../ErdosSwarm/Erdos30FactorialPrimeInterval.lean)

For $M\ge3$ the minimum of (5) on $[a,b]$ occurs at an endpoint. In fact, writing $v=Mx^2$, multiplying $F'_M(x)$ by $2x^2(v+1)^2>0$ gives
$$
 -2v^2+(3M-4)v+M-2.
$$
This quadratic has one negative root and one positive root, and is positive at zero. Hence $F_M$ first increases and then decreases for $x>0$. The exact endpoint comparisons are

| $M$ | $F_M(7/6)$ | $F_M(9/7)$ | Target $c$ | $\min(F_M(a),F_M(b))-c$ |
|---:|---:|---:|---:|---:|
| $64$ | $3030/5551$ | $25655/47097$ | $49/90$ | $133/470970$ |
| $16$ | $114/205$ | $6671/12105$ | $11/20$ | $53/48420$ |

**Corollary for boxes.** Every sufficiently large set of size $n$ with the integer box model of §2 satisfies $s(A)\ge(25655/47097)\sqrt n>(49/90)\sqrt n$. For a squared-norm level, the corresponding lower bound is $(6671/12105)\sqrt n$. Both applications satisfy $Mx^2\ge2$ on the whole interval. The two target coefficients exceed $\sqrt{8/27}$ since $27(49/90)^2-8=1/300$ and $27(11/20)^2-8=67/400$.

The Lean theorem `exists_threshold_sidon_subset_of_eight_digit_box` chooses a single $n_0$ before the dimension, source monoid and integer coordinate map. Its finite estimate keeps the exact pair and triple counts in (1). For $M=64$, clearing the positive denominators in $F_{64}(x)-25655/47097$ gives $(9-7x)(234560x^2-129024x-162223)$. The quadratic is positive for $x\ge 7/6$, and the first factor vanishes at $x=9/7$. This proves the coefficient at the closed endpoint. The root-import examples check both endpoint fractions, the exact margin over $49/90$ and a family of varying box models. [Lean box theorem](../../../../ErdosSwarm/Erdos530BoxOccupancy.lean) · [Root-import examples](CheckBoxOccupancy.lean)

The Lean theorem `exists_threshold_sidon_subset_of_eight_digit_level` uses a prime $p>98$ in the same interval. The least residues recover the integer digits, so the modular image stays on the specified squared-norm level and its triple spans have cap 16. Clearing the positive denominator in $F_{16}(x)-6671/12105$ gives $(9-7x)(15248x^2-8064x-9415)$. The quadratic is positive for $x\ge 7/6$, giving the full rational coefficient even at $x=9/7$. The root-import examples check the second row of the table and apply the theorem with a dimension, level and source monoid that may each vary with $n$. [Lean squared-norm theorem](../../../../ErdosSwarm/Erdos530BoxOccupancy.lean) · [Root-import examples](CheckBoxOccupancy.lean)

**Corollary for the augmented digit level.** Take any largest squared-norm level of the $r$-digit box, encode its points in base 16 and call the resulting integer set $B$. Put $n=|B|$, $H=4^r$, $G=\{0,\ldots,H\}\cup H\{0,\ldots,H\}$ and $N=|B\cup G|$. Equal pair sums in $B$ give equal digit sums in every coordinate because the largest digit sum is $14$. The accepted digit-level theorem gives $8^r/(49r+1)\le n\le8^r$. In particular $n\to\infty$. The two progressions in $G$ meet in $\{0,H\}$, so $|G|=2H$ and
$$
 1\le\frac{N}{n}\le 1+2(49r+1)2^{-r}.
$$
The Sidon subset found in $B$ is also a Sidon subset of $B\cup G$. For all sufficiently large $r$ this gives
$$
 \frac{s(B\cup G)}{\sqrt N}\ge
 \frac{6671/12105}{\sqrt{1+2(49r+1)2^{-r}}}
 >\frac{11}{20},
$$
using the strict margin in the second row of the table. The Lean theorem `eventually_exists_sidon_subset_of_max_digitLevel` produces the subset in $B$ for every maximizing level, including ties. For $r\ge19$, induction gives $512(49r+1)\le 2^r$. Consequently $n\ge4^r$ and $N/n\le257/256$. The exact comparison $(11/20)^2(257/256)<(6671/12105)^2$ gives the strict inequality once $4^r$ reaches the uniform cardinality threshold. The root-import examples apply the theorem to an arbitrary sequence of maximizing levels and check two tied one-digit levels with different augmented cardinalities. [Lean ratio bound and Sidon corollary](../../../../ErdosSwarm/Erdos530AugmentedDigitLevel.lean) · [Root-import examples](CheckBoxOccupancy.lean)

The distinction between the two sets is visible at this same prime. For large $r$, $p\le(9/7)\sqrt n\le(9/7)(\sqrt8)^r\le H$, so the accepted class-count theorem gives exactly $p$ modular classes on $B\cup G$. The digit coordinates on the restriction $B$ separate all $n$ points. The no-carry, size and class-count statements are Lean-checked. The structural implication for arbitrary sets in the middle energy range remains open. [Lean digit levels](../../../../ErdosSwarm/Erdos530DigitLevel.lean) · [Middle-energy example and remaining implication](../../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

## 4. Exact computations

Run the checker, the repository audit and the Lean examples from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/box-occupancy/check.py
./scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckConditionalProjection.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckProjectionMoments.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckTripleSpan.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckBoxSpan.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckLevelSpan.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckBoxOccupancy.lean
lake env lean experiments/erdos530/lower-middle-energy2/box-occupancy/CheckDigitTuple.lean
~~~

In the eight-by-eight square over $\mathbb F_{11}$, the origin and the two unit vectors attain the cap 64. The affine span of $(0,0),(1,0),(2,0)$ meets the same square in eight points. [Lean box examples](CheckBoxSpan.lean)

Over $\mathbb F_{101}$, the three-dimensional eight-digit level of squared norm 41 has 15 points. The triple $(0,4,5),(0,5,4),(1,2,6)$ spans the plane $x+y+z=9$, which contains 12 of them. A smaller prime can preserve distinct digits and still introduce collinearity. At $p=43$ the cyclic permutations of $(0,1,7)$ have integer squared norm 50, and the third lies on the line through the first two at parameter 7. Lean checks both examples. [Lean level examples](CheckLevelSpan.lean)

The Lean examples recover the pair count from a singleton and check all four kinds of collision in the three-dimensional space over the field of order three. Among its 729 maps to the plane, 81 collapse a specified collinear triple and nine collapse a specified noncollinear triple. All nine also collapse a fourth point in that plane, and only one collapses a specified fourth point outside it. The moment examples recover (3)–(4) from the root import, including vanishing counts on the empty set and the quadruple count on a three-point set. [Lean conditional examples](CheckConditionalProjection.lean) · [Lean moment examples](CheckProjectionMoments.lean)

The checker enumerates all 7,338 fibre-size profiles of total size at most 24. It computes the exact mean occupancy on every subset of $\mathbb F_3^2$ and on three further sets, totalling 60,227 linear maps. A nine-point plane and one point outside it in $\mathbb F_3^3$ give mean occupancy $4961/729$, above the bound $60/11$ from (1). Over all 729 maps, its mean pair, triple and quadruple counts are $5$, $8/3$ and $146/81$. Among its 120 triples, the affine span meets the set in three points for 12 triples, four points for 36, and nine points for 72. The checker compares triple and quadruple counts with direct affine-span enumeration and checks all 221,535 parabola pullbacks using the accepted Sidon test. It also checks the October report's scalar formula at four primes, box intersections with lines and planes, all 4,308 triple spans on three-dimensional digit levels modulo $101$, and the rational endpoint calculations. The largest plane intersection among those levels has 12 points. [Exact checker](check.py)

At $r=14$, the coefficients of $(\sum_{j=0}^7 z^{j^2})^{14}$ give a largest level at $t=239$ with $n=28{,}347{,}923{,}604$. Here $H=16^7$. The level meets the low interval and the multiples of $H$ in two disjoint sets, each of size $[z^{239}](\sum_{j=0}^7 z^{j^2})^7$. In the first set the high seven digits vanish, in the second the low seven vanish, and the exceptional endpoints $0,H,H^2$ do not belong to this level. Thus $N=28{,}884{,}793{,}466$. At the prime $p=206{,}209$, taking the ceiling in (1) guarantees **93,482** points. The pair term alone guarantees 91,649 at the same prime. These numbers evaluate the proved bounds by exact arithmetic. [Level and scaffold calculation](check.py)

For the unrestricted problem, Bailleul–Riblet obtained the lower coefficient $1/(3\sqrt3)$. The earliest proof of $2/(3\sqrt3)$ in the available sources is the October sidon-palomar report, followed by Park's independent proof. Phal–Gemini address the upper bound for the minimum of $s(A)$ over all inputs of a given size. The coefficients in this note use the specified box and level hypotheses. The literature comparison is limited to the offline sources. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338) · [Phal–Gemini, upper bound](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
