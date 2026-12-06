# Sidon lifts from the incidences of a projective plane

In the binary rows of the middle-energy example, each pair of row starts determines a gap that occurs at all $L$ offsets. Assigning rows to points of a projective plane and offsets to lines selects exactly one occurrence of each such gap among the assigned rows. At $L=k^2$ this gives $(1+o(1))\sqrt N$ Sidon points. The matching upper bound for the size of *any* Sidon subset of these rows is already known. The construction below gives the heavy gaps in the witness, also for rows with holes.

The number $D=|A-A|$ limits this construction. Its best mean is at most $4D^{3/8}$, even if the input is restricted and the two coordinate maps are chosen freely before the random labelling. The following limits are exact. The second column counts all retained points. The third counts the extra points beyond what one representative per label on either axis can give in the same selection.

| Input as its parameter tends to infinity | Best projective-plane mean divided by $\sqrt N$ | Best mean surplus for any uniformly relabelled rectangle-free template, divided by $\sqrt N$ |
|---|---:|---:|
| Binary rows, $L=k^2$ | $1$ | $1$ |
| A largest squared-norm level of the box with digits $0,\ldots,7$ | $0$ | $0$ |
| The level together with the two progressions of §6 of the middle-energy note | $0$ | $0$ |

The earliest proof of the universal coefficient $c_0=2/(3\sqrt3)$ in the available sources is the October 2026 sidon-palomar report, followed by Park's independent proof. In the October fibre-matching construction, a selected fibre can contribute a second point when its assigned difference is available. For half-window compression at modulus $m$, the expected number of extras is at most $|\Delta^+(A)|/m$, where $\Delta^+(A)$ is the set of positive differences. On the binary rows with $m\asymp N$ this is $O(k)$. The combined estimate (9) of the middle-energy note has limiting coefficient exactly $c_0$ on all three families. Taking the better of that certified estimate and the plane mean therefore gives limiting coefficients $1,c_0,c_0$ in the order shown. The results here have paper proofs and exact finite checks. [October report, Theorem 1.1 and Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park, Theorems 1 and 3](https://doi.org/10.5281/zenodo.24528338) · [Middle-energy note, §§5–6](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

## 1. Selecting several representatives of a label

Let $A$ be a finite set of real numbers. On a restriction $H\subseteq A$ suppose there are coordinates $x,y$ with values in abelian groups. The pair $(x,y)$ is injective, and each coordinate takes equal pair sums in $H$ to equal pair sums. Choose a Sidon set of labels in each coordinate and restrict to the points with both labels chosen. Write $H$ for this resulting set of $h$ candidate points, regarded as edges of a bipartite graph. The two label sets have sizes $a,b$ and can include unused labels. A Sidon set here allows equal summands and determines the unordered pair, with multiplicity, from its sum.

**Lemma 1.** Any rectangle-free subgraph $S$ of this graph lifts to a Sidon subset of $A$. In a separated sum model, where the source point with labels $(i,j)$ has the form $u_i+w_j$, a subgraph containing a rectangle has a nontrivial equal sum.

**Proof.** An equality between two sums of retained points identifies the unordered pair of first labels, and separately the unordered pair of second labels. If one pair is repeated, these data already determine both edges with multiplicity. If both pairs are distinct, the only two different matchings of the labels are the diagonals of a rectangle. In the separated sum model the diagonals of four present corners sum to the same real number. This also proves the converse there. $\square$

For an output with $e$ edges and $a_S,b_S$ used labels, define its surplus by
$$
                         J(S)=e-\max(a_S,b_S).
$$
One can keep exactly one edge per used label on either chosen axis. Thus this measures the gain over the better of those two choices within $S$. Adding one edge increases the surplus by either zero or one.

**Lemma 2 (pair count and random incidence).** Write $z(a,b)$ for the maximum number of edges in a rectangle-free $a$-by-$b$ graph. Every such graph satisfies
$$
 e(e-b)\le b\,a(a-1),\qquad e\le b+a\sqrt b,                         \tag{1}
$$
and the exchanged bounds. For a prime $p$ put $v=p^2+p+1$. Then $z(v,v)=v(p+1)$. For any $h$ candidate edges on $a,b>0$ labels, the projective-plane lift has exact mean
$$
        h\,\frac{\min(a,v)}a\frac{\min(b,v)}b\frac{p+1}{v}.          \tag{2}
$$

**Proof.** With column degrees $d_j$ each row pair belongs to at most one column, so $\sum_j d_j(d_j-1)\le a(a-1)$. Cauchy–Schwarz gives the first inequality. For $e\ge b$ we have $(e-b)^2\le e(e-b)$, giving the second, which also holds if $e<b$.

Take the one- and two-dimensional subspaces of $\mathbb F_p^3$ as points and lines, joined by inclusion. Counting nonzero vectors up to scaling gives $v$ points. Nonzero linear forms up to scaling give $v$ kernels, hence $v$ lines. A line has $p+1$ points, and the quotient by a point gives $p+1$ lines through it. Two distinct points span a unique line. The incidence graph is rectangle-free and its $v(p+1)$ edges give equality in (1)'s quadratic inequality.

Independently match $\min(a,v)$ row labels uniformly to distinct points and $\min(b,v)$ column labels uniformly to distinct lines, each time choosing the matched subsets uniformly on both sides. Keep a candidate edge when its labels were assigned an incident point and line. A given edge survives with the probability in (2) after removing the factor $h$. Lemma 1 proves the Sidon assertion for every outcome. Empty hosts give size zero. $\square$

## 2. A bound in terms of the original differences

**Theorem 3.** Let $D=|A-A|$ with $A$ nonempty. Over every restriction, pair of sum-preserving coordinates and choice of Sidon label sets, the mean in (2) is at most $4D^{3/8}$. More generally, fix *any* rectangle-free graph $F$ on the two label sets and independently permute its two sides uniformly. Keep its intersection $S$ with the candidate edges. Then
$$
                     \mathbb E J(S)\le 2D^{3/8}.                     \tag{3}
$$
The bounds also hold for a mixture of choices made before the independent labellings. In particular, $D=o(N^{4/3})$ forces both normalized quantities in the table to tend to zero for $N=|A|\to\infty$.

**Proof.** In a Sidon set, $u-w=u'-w'\ne0$ gives $u+w'=u'+w$. Identifying the unordered pairs forces $u=u'$ and $w=w'$, since the other matching would give $u=w$. Write $a_0,b_0$ for the numbers of labels actually occurring in $H$. Choose one point per first label. These representatives are Sidon because their first labels are distinct and Sidon. So $a_0(a_0-1)\le D-1$ by uniqueness of ordered nonzero differences, and likewise for $b_0$. More generally, an ordered pair of points differing in *both* labels has a difference that determines that pair among all such pairs. Equality of source differences implies equality of coordinate differences by rearranging a pair-sum equality. Each of the two nonzero coordinate differences recovers its ordered pair of labels, and joint injectivity recovers the points. There are at least $h(h-a_0-b_0+1)$ such ordered pairs, since at most $a_0+b_0-1$ candidates share some label with a given point, including the point itself. Consequently
$$
 h^2\le h(a_0+b_0-1)+D-1\le 2h\sqrt D+D,\qquad
 h\le(1+\sqrt2)\sqrt D.                                               \tag{4}
$$
Here $a_0+b_0-1\le\sqrt{4D-3}$. This counting argument takes place in the original difference set and permits additional equalities in the coordinate images.

Let $M=\max(a,b)$ and assume $h>0$. Then $M\ge\sqrt h$. Since $p+1\le 2\sqrt v$ and $\min(M,v)/(M\sqrt v)\le1/\sqrt M$, (2) is at most $2h/\sqrt M\le 2h^{3/4}$. Now $(1+\sqrt2)^3<(5/2)^3<16$ proves the first constant.

For (3) suppose $b=M$. Before permuting, mark one edge in each of the $b_F$ nonempty columns of $F$. Equation (1), applied after dropping empty columns, leaves at most $a\sqrt{b_F}\le a\sqrt b$ unmarked edges. After intersecting with $H$, every surviving marked edge has its own column. Thus $J(S)$ is at most the number of surviving unmarked edges. Each unmarked edge lands in $H$ with probability $h/(ab)$, giving $\mathbb E J(S)\le h/\sqrt b$. Interchanging the axes covers $a=M$. Use (4) again. $\square$

## 3. Binary rows and their aspect ratio

**Theorem 4.** For positive integers $k,L$ let
$$
 A_{k,L}=\{2L\,2^i+j:0\le i<k,\ 0\le j<L\},\qquad N=kL,
$$
and put $t=s(\{0,\ldots,L-1\})$, the largest size of an interval Sidon set. On the row and offset axes the largest rectangle-free selection with Sidon projections has size exactly $z(k,t)$. On these axes consider also the best mean (2) and the best expected surplus in (3). If $k,L\to\infty$ and $k=o(L)$, all three quantities, divided by $\sqrt{kL}$, equal
$$
                        \min\{1,\sqrt{k/\sqrt L}\}+o(1).             \tag{5}
$$

**Proof.** Offset sums are in $[0,2L-2]$, so a source sum determines the offset sum and the sum of the binary row labels. A sum of two powers of two determines the unordered summands, including a repeated power. Every row is therefore available, and any $t$ Sidon offsets give a complete $k$-by-$t$ host in a separated sum model. Lemma 1, monotonicity of $z$ and the definition of $t$ give the finite equality.

The classical interval theorem gives $t\sim\sqrt L$. For the lower side one can take representatives of Ruzsa's $q-1$ point cyclic template at $q(q-1)\le L$, $q\sim\sqrt L$. The prime number theorem supplies primes in fixed relative intervals. The upper side also follows from the accepted window inequality with one row. [Bailleul–Riblet, introduction](https://arxiv.org/abs/2605.03181) · [Park, Ruzsa construction](https://doi.org/10.5281/zenodo.24528338) · [Middle-energy note, Theorem 1](../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family) · [Phal–Gemini, interval window lemma](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

Let $u=\min(k,t)$ and $M=\max(k,t)$. Take a prime $p$ with $v=p^2+p+1\le M$ and $v\sim M$, again by the prime number theorem. The larger side fills the plane, so every assigned label on the smaller side has all $p+1$ neighbours. The size in every labelling is $(p+1)\min(u,v)=(1+o(1))u\sqrt M$. By (1),
$$
 z(k,t)\le\min(k+t\sqrt k,\ t+k\sqrt t)\le u\sqrt M+k+t.
$$
The surplus costs at most $\max(k,t)$ points in the construction. Both $k/\sqrt{kL}$ and $t/\sqrt{kL}$ tend to zero. Substitution of $t\sim\sqrt L$ proves (5).

For fixed $k$, the finite formula also yields $z(k,t)=t+\binom{k}{2}$ whenever $t\ge\binom{k}{2}$ and $k\ge1$. Each nonempty column contributes at most one plus its number of row pairs. Conversely, use one column of degree two for every pair and fill the other columns with a single edge. $\square$

**The heavy gaps at $L=k^2$.** Choose $v\le\min(k,t)$ with $v\sim k$ and use the full $v$-by-$v$ plane. For $i<i'$ the difference $2L(2^{i'}-2^i)$ occurs exactly $L$ times in $A_{k,L}$. The offset difference must vanish modulo $2L$, hence must be zero, and the difference of the row labels identifies their ordered pair. In the lift each of the $\binom v2$ assigned row pairs meets at exactly one offset. Each selected offset contains $p+1$ rows, giving size $v(p+1)$ and surplus $vp$. Here $L/\sqrt N=\sqrt k\to\infty$. The original window upper bound $s(A_{k,L})=(1+o(1))\sqrt{kL}$ for $k=o(L)$ supplies the upper endpoint even for freely chosen coordinate maps. At $k=59$, Ruzsa's template for $q=59$ and the order-seven plane give **456 Sidon points** and 1,596 different row gaps, each with 3,481 occurrences in the input. [Middle-energy note, Theorem 1](../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family)

The original difference count is $D=(k(k-1)+1)(2L-1)$. Each distinct ordered row difference, including zero, gives a disjoint interval of $2L-1$ offset differences. Thus $D\sim 2k^4$ at $L=k^2$. This example attains order $D^{3/8}$ in both estimates of Theorem 3. If $L/k^2\to\infty$ and $k\to\infty$, even freely chosen coordinates give mean and mean surplus $o(\sqrt{kL})$ by Theorem 3, while $s(A_{k,L})\sim\sqrt{kL}$.

## 4. Arbitrary holes and the multiplicities actually used

**Theorem 5.** Let $N,k,L$ be positive integers. Suppose $N$ source points have injective, sum-preserving coordinates in $X\times[0,L)$ with integer offsets, where $X$ is a Sidon set of $k$ row labels. Write $\sigma=N/(kL)$. Choose primes $q,p$ with $m=q(q-1)\ge L$ and put $b=q-1$, $v=p^2+p+1$, $a'=\min(k,v)$, $b'=\min(b,v)$. There is a random Sidon subset $S$ satisfying
$$
                \mathbb E|S|=\frac{N\,a'b'(p+1)}{k m v}.              \tag{6}
$$
For $k,L\to\infty$, $k=o(L)$, this gives
$$
        \frac{s(A)}{\sqrt N}\ge (1-o(1))\sqrt\sigma\,
                           \min\{1,\sqrt{k/\sqrt L}\}.
$$
In particular at $L=k^2$ the coefficient exceeds $c_0$ whenever $\liminf\sigma>4/27$.

For holes in the actual binary rows $A_{k,k^2}$ with $\sigma$ bounded away from zero, a single outcome has at least $(\sigma-o(1))k^{3/2}$ points and uses at least $(\sigma^2/2-o(1))k^2$ different row gaps, each of multiplicity at least $k^{7/4}$ in the perforated input.

**Proof.** Uniformly translate Ruzsa's Sidon set of size $b$ modulo $m$. Reduction modulo $m$ is injective on the offsets and preserves sums. In the lift of Lemma 2, a specified row is matched with probability $a'/k$, and a specified offset with probability $(b/m)(b'/b)=b'/m$. The assigned point and line are then independent and uniform. This proves (6). Take $m\sim L$ from above and $v\sim\max(k,b)$ as in Theorem 4. The numerator after accounting for $\sigma$ gives $(1+o(1))\sigma\min(k,\sqrt L)\sqrt{\max(k,\sqrt L)}$. Dividing by $\sqrt N$ proves the coefficient. The cardinality guarantee $\sqrt\sigma-o(1)$ for Sidon row labels can also be obtained by flattening $(x_i,j)$ to $iL+j$ and translating an interval-length cyclic template. The incidence construction permits an additional count of heavy gaps in its witness. [Accepted row flattening](../lower-low-energy/differences.md#the-remaining-low-energy-regime) · [Arbitrary-label row estimates](../lower-middle-energy2/row-holes/NOTES.md)

For a binary row pair $i<i'$ let $m_{ii'}$ count common occupied offsets. It is the exact multiplicity of their pure row gap by the same difference argument as in §3. The probability this gap occurs in $S$ is exactly
$$
             m_{ii'}\,\frac{b'}{m}\frac{\binom{a'}2}{\binom k2}
                            \frac1v \qquad(k\ge2).                  \tag{7}
$$
Indeed the two rows must be matched, and a given common offset must be matched to the unique line through their two points. Those events for different offsets are disjoint for this pair. This uses the uniform sampling of the matched row subset.

At $L=k^2$ choose $m\sim k^2$ and $v\sim k$ as above. The factor multiplying $m_{ii'}$ in (7) is $O(k^{-2})$. Pairs with $m_{ii'}<k^{7/4}$ therefore contribute at most $O(k^{7/4})$ expected represented gaps in total. By Markov's inequality the probability that more than $k^{15/8}$ such gaps occur is $O(k^{-1/8})$. The size of every outcome is at most $v(p+1)=O(k^{3/2})$. Discarding the exceptional outcomes loses $o(k^{3/2})$ in the size expectation, so some remaining outcome has $e\ge(\sigma-o(1))k^{3/2}$ by (6). Its column degrees supply at least $(e^2/b'-e)/2\ge(\sigma^2/2-o(1))k^2$ represented row pairs by Cauchy–Schwarz. Each occurs only once. Subtracting $k^{15/8}=o(k^2)$ leaves the claimed number of heavy gaps. Their multiplicity is at least $k^{1/4}\sqrt N$. $\square$

## 5. Digit levels and the adjoined progressions

**Theorem 6.** Let $B$ be any largest squared-norm level of the $r$-digit box $\{0,\ldots,7\}^r$, encoded in base 16. Set $H_0=4^r$ and $G=[0,H_0]\cap\mathbb Z\ \cup\ H_0([0,H_0]\cap\mathbb Z)$. For $A=B$ or $B\cup G$, both optimized means in the table tend to zero after division by $\sqrt{|A|}$. On $B\cup G$ even the plane mean plus an arbitrary Sidon-compatible completion from $G$ is less than $\sqrt{|A|}/100$ for $r\ge512$.

**Proof.** Put $n=|B|$. The squared norm has at most $49r+1$ values, so $n\ge 8^r/(49r+1)$. A difference of two digit vectors has at most $15$ choices in each position, hence $|B-B|\le15^r$. Theorem 3 bounds the two means on $B$ by $4\cdot15^{3r/8}$ and $2\cdot15^{3r/8}$. Their ratios tend to zero because $15^3/8^4=3375/4096<1$. These bounds permit every restriction and sum-preserving chart, including changes mixing digits.

For a lift on the augmented set, restrict its candidate sites to $B$ while keeping its original labels and template. Unused labels are allowed in (2)–(4), so the same bounds control the contribution on $B$. Any Sidon subset of $G$ has size at most $2(1+\sqrt{2H_0})\le5\cdot 2^r$. Indeed each progression contributes $s$ points with $\binom s2\le H_0$ distinct positive step differences. This controls every outcome, including the extra points in an adaptive completion. The surplus increases by at most one for each added point.

Consequently the normalized upper bound for the larger mean, including the completion, is
$$
  4\sqrt{49r+1}\,(3375/4096)^{r/8}
       +5\sqrt{49r+1}\,2^{-r/2}.                                     \tag{8}
$$
At $r=512$ each term is below $1/200$, as checked in integer arithmetic by taking respectively the eighth power and the square. Put $w_r=(49r+50)/(49r+1)$. The successive ratios of those powers are $w_r^4(3375/4096)$ and $w_r/2$. Both are below one at $512$ and decrease thereafter. This proves the stated threshold. The lower endpoint zero follows from nonnegativity. $\square$

The accepted projection theorem gives Sidon subsets of size greater than $(63/100)\sqrt{|B\cup G|}$ for all sufficiently large $r$. [Digit model and scaffold, §6](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove) · [Accepted projection bound](../lower-middle-energy2/box-occupancy/POISSON.md)

All three families satisfy the heavy-pair hypothesis. For each fixed $K$, at most $K\sqrt N D$ pairs have a gap of multiplicity at most $K\sqrt N$. On the binary rows $D\sim2N^{4/3}$ and the ordered additive energy is asymptotic to $4N^{8/3}/3$. Both digit examples lie in $[0,16^r]$, so $D\le2\cdot16^r+1=o(N^{3/2})$ using $N\ge8^r/(49r+1)$. Cauchy–Schwarz gives $E(A)\ge N^4/D$, while the accepted digit energy bound $E(B)\le344^r$ and the cost $4|G|N^2$ of adding the progressions give $E(A)=o(N^3)$. Thus the fraction of light pairs tends to zero and $E(A)/N^{5/2}\to\infty$ on each family. [Binary difference multiplicities and energy](../lower-low-energy/differences.md#the-remaining-low-energy-regime) · [Digit energy and scaffold](../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

**Proposition 7 (choosing the graph after seeing the digits).** On the original digit coordinates, split the positions into two blocks of sizes $d\le r-d$. In *every* rectangle-free selection with Sidon projections, $J(S)\le3\cdot15^{3r/8}$, regardless of how the edges are chosen. If $d\ge r/4$, its entire size is at most $5\cdot15^{3r/8}$. If every used label on each side occurs at least twice, its entire size is at most $6\cdot15^{3r/8}$ for every split.

**Proof.** The two support sizes satisfy $a(a-1)\le15^d-1$ and $b(b-1)\le15^{r-d}-1$ by directed differences of the Sidon projections in their own coordinates. Hence $a\le2\cdot15^{d/2}$ and $b\le2\cdot15^{(r-d)/2}$. From (1), $J(S)\le e-b\le a\sqrt b\le 2\sqrt2\,15^{(r+d)/4}\le3\cdot15^{3r/8}$. If $d\ge r/4$, then $b\le2\cdot15^{3r/8}$ and $e\le b+a\sqrt b$. Under the degree condition $\max(a,b)\le e/2$, so $e\le2J(S)$. $\square$

This gives exact normalized optima $1,0,0$ for the *size* of adaptive selections using every active label at least twice on both prescribed axes. On binary rows the full plane has that property. On digits the last bound of Proposition 7 is $o(\sqrt n)$. Even if a completion from $G$ supplies some missing second occurrences, the final size is at most twice the final surplus, and the surplus increases by at most $5\cdot2^r$. Without a degree requirement, a one-digit split illustrates the contribution possible on a single axis. One fixed digit leaves at least $n/8$ points for some value. Their Sidon subsets, of size at least $(c_0-o(1))\sqrt{n/8}$ by the universal bound, give stars with surplus zero.

The gain on the rows uses a supply of aligned heavy gaps and two Sidon systems of labels. The digit family shows that popularity of the input differences alone cannot guarantee a positive mean gain from independently relabelling these templates. Proposition 7 also controls adaptive choices on disjoint blocks of the original digits. An adaptive choice in arbitrary new coordinates and a fixed improvement over $c_0$ for general middle-energy sets remain open.

## Exact finite checks

Run from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-heavy-lift/check.py
./scripts/check.sh
~~~

The checker enumerates all 65,536 subsets of a four-by-four Sidon product and all 6,912 host/template pairs on two-by-three and three-by-two grids with a rectangle-free template. It checks the individual lifts by pair sums including the diagonal, verifies (2) on all 8,820 pairs of injections of two and three labels into the Fano plane, and recomputes (6) and each row-pair probability (7) on three perforated hosts. It builds the planes of orders $2,3,5,7$ and their binary-row witnesses, and checks the finite threshold in (8). The Ruzsa and pair-sum routines come from the accepted checkers.

For the following small levels, the computation also maximizes (2), the adaptive rectangle-free size, and the adaptive surplus over every restriction and every bipartition into two nonempty digit blocks. Once $v\ge\max(a,b)$ the factor $(p+1)/v$ decreases with $p$, so the primes $2,3,5$ exhaust the mean optimization in these examples.

| Digits | Squared norm | Level size | Best mean (2) | Largest adaptive size | Largest adaptive surplus |
|---:|---:|---:|---:|---:|---:|
| 2 | 25 | 4 | $9/7$ | 3 | 0 |
| 3 | 41 | 15 | $3$ | 7 | 0 |
| 3 | 50 | 15 | $3$ | 9 | 0 |

At $r=2$ the augmented set has $s(G)=10$ and $s(B\cup G)=12$. Exhausting the $\binom{17}{6}=12{,}376$ six-element subsets of $[0,16]\cap\mathbb Z$ shows that each repeats a positive difference. Each progression in $G$ therefore contributes at most five Sidon points, and $B\setminus G=\{52,67\}$. The Sidon witness $\{1,2,4,9,13,32,52,67,96,112,208,240\}$ attains both upper bounds upon intersection with the respective sets.

The comparison uses the offline October report, Park, Bailleul–Riblet and Phal–Gemini. A wider literature and priority check was unavailable offline.
