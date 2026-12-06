# Sum and difference multiplicities on a binary-labelled set

Let \(A\) be a finite real set of size \(N\). Choose \(C\subseteq A\) of
size \(h\) and an injective map \(f:C\to V\) into a binary vector space.
Assume \(a+b=c+d\) in \(C\) implies \(f(a)+f(b)=f(c)+f(d)\), including
equalities involving doubles. For \(B\subseteq A\), form the binary
space with one symbol \(u_b\) per point and the relations
\(u_a+u_b=u_c+u_d\) for every true pair-sum equality in \(B\).
Taking one representative of each distinct symbol gives such a \(C\)
of size \(d_2(B)\). The symbols are computed on the chosen restriction.
[Binary symbols and the finite pair bound, §4](NOTES.md#4-difference-and-sum-multiplicities)

Write \(r_P^-(d)\) and \(r_P^+(s)\) for the numbers of ordered pairs of
points of \(P\) with signed difference \(d\) and sum \(s\), respectively.
In the popular-difference case of the lower-bound work on Erdős #530,
almost every pair has a gap represented more than \(K\sqrt N\) times
for each fixed \(K>0\). In this case
every reflected copy \(t-A\) meets every such \(C\) in \(o(N)\) points,
uniformly in \(t,B,C\). A second conclusion concerns the intrinsic count
\[
 T(C)=\sum_{a,b\in C}r_C^-(a-b)\,r_C^+(a+b).
\]
It is at most \(h^3\). Among nonempty binary-labelled real sets, equality
characterizes the translates of binary cubes in which every choice of
digit sums in \(\{0,1,2\}^r\) gives a different real sum. Lean checks
the weighted estimate (1), the ambient estimate (2) and its integer
product thresholds, both finite reflection estimates (4), and the two
inequalities for the sextuple count in (6). The equality classification,
entropy and asymptotic conclusions have paper proofs.
[Finite Lean proofs](../../../../ErdosSwarm/Erdos530WeightedPairs.lean) ·
[Root-import checks](CheckWeightedPairs.lean) ·
[Accepted indicator-weight bound](../../../../ErdosSwarm/Erdos530BinaryPairCount.lean)

## 1. Weights and the ambient multiplicities

**Theorem 1.** For all real weights \(F\) on \(C-C\) and \(G\) on \(C+C\),
\[
 \left|\sum_{a,b\in C}F(a-b)G(a+b)\right|
 \le \sqrt h\,\left(\sum_d |F(d)|^2\right)^{1/2}
              \left(\sum_s |G(s)|^2\right)^{1/2}.                 \tag{1}
\]
The constant \(\sqrt h\) is attained on every nonempty \(C\).

**Proof.** Put \(X=f(C)\). Group the pairs \((a,b)\) by
\(w=f(a)+f(b)\). The sum \(s=a+b\) determines \(w\) by hypothesis.
The difference \(d=a-b\) also determines \(w\), since \(a-b=c-e\)
gives \(a+e=c+b\), and each element of \(V\) is its own negative.
Let \(D_w,S_w\) be the realized differences and sums in group \(w\).
Each family is disjoint across distinct \(w\). Let \(E_w\subseteq
D_w\times S_w\) be the realized \((d,s)\). Each cell determines the
ordered pair by \(a=(s+d)/2,\ b=(s-d)/2\). Consequently
\[
 n_w=|E_w|=|X\cap(X+w)|\le h,
\]
since \(f(a)\) and \(w\) uniquely determine \(b\) when it exists.
Cauchy–Schwarz on the \(n_w\) cells bounds the absolute contribution
of group \(w\) by
\[
 \sqrt{n_w}\left(\sum_{(d,s)\in E_w}|F(d)|^2|G(s)|^2\right)^{1/2}
 \le\sqrt{n_w}\,\|F|_{D_w}\|_2\,\|G|_{S_w}\|_2.
\]
Sum over \(w\), use \(n_w\le h\), and apply Cauchy–Schwarz to the
two families of norms. For equality in (1), use the indicator of
\(\{0\}\) and the indicator of \(\{2a:a\in C\}\). The left side is \(h\).
The empty set gives zero on both sides. ∎

**Corollary 2.** With both multiplicities computed in the whole ambient set,
\[
 \sum_{a,b\in C}\sqrt{r_A^-(a-b)\,r_A^+(a+b)}\le N^2\sqrt h .    \tag{2}
\]
Indeed the two weights \(\sqrt{r_A^-},\sqrt{r_A^+}\) each have squared
norm at most \(N^2\) on the domains of (1). Each multiplicity function
sums to \(N^2\) on its full support.

For \(N>0,\ t>0\), the fraction of the \(N^2\) ambient ordered pairs
belonging to \(C^2\) and satisfying \(r_A^-r_A^+\ge tN\) is therefore
at most \(\sqrt{h/(tN)}\). In particular, if \(\delta_t\) is the
ambient fraction with product strictly below \(tN\), then
\[
       (h/N)^2\le \delta_t+\sqrt{h/(tN)}.                         \tag{3}
\]
If \(\delta_t\to0\) for each fixed \(t>0\) along a sequence \(N\to\infty\),
then \(\max_{B\subseteq A}d_2(B)/N\to0\). Use \(h\le N\) in (3), take
the limsup for each fixed \(t\), then let \(t\to\infty\). A direct
finite use of (2) is to sort the \(N^2\) ambient square roots in
increasing order. The sum of the first \(h^2\) must be at most
\(N^2\sqrt h\) for \(h=d_2(B)\) on every restriction.

## 2. Reflections under the popular-difference hypothesis

**Theorem 3.** For a finite set of signed gaps \(D\), let \(L\) count
the ordered pairs in \(A^2\) whose difference is outside \(D\). For
every real \(u\), put \(R_u=C\cap(u-A)\) and \(m_u=|R_u|\). Then
\[
 h m_u\le 2L+|D|\sqrt h,\qquad
 m_u^2\le 2L+|D|\sqrt{m_u}.                                      \tag{4}
\]

**Proof.** Of the \(h m_u\) pairs \((a,b)\in C\times R_u\), at most
\(L\) have \(a-b\notin D\). A pair with \(a+b\notin u+D\) maps to
\((a,u-b)\in A^2\) with difference outside \(D\). This map is
injective, so the second test loses at most \(L\) further pairs.
Use (1) with the indicators of \(D,u+D\) on \(C^2\). For the second
inequality apply the first to \(R_u\) with its inherited labelling.
Every \(b\in R_u\) still belongs to \(u-A\). ∎

Suppose \(N\to\infty\) and, for each fixed \(K>0\), all but
\(o_K(N^2)\) ambient pairs have \(r_A^-(a-b)>K\sqrt N\). Take \(D\)
to be these popular gap values. Then \(L=o_K(N^2)\) and
\(|D|\le N^{3/2}/K\) by counting pairs. The second inequality in
(4), divided by \(N^2\), bounds \((m_u/N)^2\) by \(2L/N^2+1/K\).
Taking the limsup and then \(K\to\infty\) proves
\[
       \sup_{B,C,u}|C\cap(u-A)|=o(N).                             \tag{5}
\]
In particular, if at most a fixed number of reflected copies \(u-A\)
cover all but \(o(N)\) elements of \(A\), every restriction has
\(d_2(B)=o(N)\), uniformly. A single copy suffices when \(A\) is
centrally symmetric. Formula (4) also bounds a single exceptional
large mixed sum multiplicity \(r^+_{C,A}(u)=m_u\).
[Popular-difference hypothesis, §6](../../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

## 3. The intrinsic six-variable count

**Theorem 4.** The integer \(T(C)\) counts the ordered sextuples in
\(C^6\) satisfying \(a-b=c-d,\ a+b=e+f\). With the groups from §1,
\[
 T(C)\le\sum_w n_w^2\le h^3.                                     \tag{6}
\]
For \(h>0\), equality throughout is equivalent to both \(X\) being an
affine subspace and every realized \(E_w\) filling \(D_w\times S_w\).
In this case \(r_C^-(a-b)r_C^+(a+b)=h\) at every ordered pair.

**Proof.** Fixing the first two entries gives the two independent
choices counted by the multiplicities in \(T(C)\). In group \(w\)
both \(\sum_{d\in D_w}r_C^-(d)\) and \(\sum_{s\in S_w}r_C^+(s)\)
equal \(n_w\). Summing the product over the whole rectangle thus gives
\(n_w^2\). The exact deficit is
\[
 h^3-T(C)=
 \sum_w n_w(h-n_w)+
 \sum_w\sum_{(d,s)\in (D_w\times S_w)\setminus E_w}
        r_C^-(d)\,r_C^+(s),                                      \tag{7}
\]
because \(\sum_w n_w=h^2\). Every weight at a missing cell is positive.
Also \(n_w=h\) exactly when \(X+w=X\). For nonempty \(X\) this
holds for every \(w\in X+X\) exactly when \(X\) is affine. Indeed,
fix \(x_0\in X\). The translate \(H=X+x_0\) contains zero, and
invariance under every \(w\in H\subseteq X+X\) makes \(H\) a subspace.
The converse follows by translating a subspace. In a full rectangle
the row degrees are \(|S_w|\) and the column degrees are \(|D_w|\).
Their product is \(n_w=h\) in the equality case. This proves (6)
also for \(h=0\). ∎

The exact maximum of \(\sum_w n_w^2\) at each cardinality \(h\) gives
a stronger upper bound on \(T(C)\) between consecutive powers of two.
[Maximum binary label energy](MAX_LABEL_ENERGY.md)

Each individual gap \(d\in D_w\) satisfies the sharper local estimate
\[
 \sum_{a-b=d} r_C^+(a+b)\le n_w\le h \qquad (a,b\in C).
\]
The sums in one row are distinct, and their column degrees total at most
the number of cells in the group. In particular, on a gap of multiplicity
\(R>0\), the average sum multiplicity is at most \(h/R\). Exchanging
rows and columns gives the analogous statement at every fixed sum.

For independent uniform points \(U,V\) of nonempty \(C\), (6) gives
\(H(U-V)+H(U+V)\ge3\log h\) for Shannon entropy with natural logs.
Indeed \(H(U\pm V)=2\log h-\mathbb E\log r_C^\pm(U\pm V)\), and
Jensen's inequality bounds the mean log of the product by
\(\log(T(C)/h^2)\le\log h\). The equality cases in this entropy
inequality are also exactly the equality cases of (6), by the
pointwise product identity.

## 4. Which real sets attain equality?

**Theorem 5.** A nonempty \(C\) as above has \(T(C)=h^3\) if and
only if there are \(r\ge0\), \(c\in\mathbb R\) and positive real
numbers \(\ell_1,\ldots,\ell_r\) such that
\[
 C=c+\left\{\sum_{i=1}^r e_i\ell_i:e_i\in\{0,1\}\right\},
 \qquad
 (n_i)\longmapsto\sum_i n_i\ell_i
 \ \text{is injective on }\{0,1,2\}^r .                          \tag{8}
\]
Thus (8) specifies the full Freiman \(2\)-isomorphism type of every
extremizer.

**Proof of necessity.** By Theorem 4, the label set is an affine
binary subspace. Its direction space \(H=X+X\) acts regularly on \(C\)
via \(g_w(a)=f^{-1}(f(a)+w)\). These permutations commute, and every
\(E_w\) is a full rectangle. A singleton gives \(r=0\). For \(h\ge2\),
let \(a_0<a_1\) be the two smallest points, \(\ell=a_1-a_0\), and
\(v=f(a_0)+f(a_1)\). The sum \(a_0+a_1\) has precisely two ordered
representations. Its column in \(E_v\) therefore has precisely the two
rows \(-\ell,\ell\). Fullness gives \(D_v=\{-\ell,\ell\}\).
The orbits of \(g_v\) partition \(C\) into pairs \(\{u,u+\ell\}\).
Write \(P\) for their lower endpoints.

Every \(g_w\) takes these pairs to pairs, by commutation with \(g_v\).
On each pair it either sends lower to lower and upper to upper, or
interchanges the orientations. The choice is constant over all pairs
for each fixed \(w\). Indeed a preserved orientation puts two sums
\(s,s+2\ell\) in \(S_w\), while a reversed orientation puts two
differences \(d,d+2\ell\) in \(D_w\). If both occur, fullness supplies
the cells \((d+2\ell,s)\) and \((d,s+2\ell)\). They give the same
first point \((s+d+2\ell)/2\) and different second points, contrary to
the definition of \(g_w\).

The orientation sign is a homomorphism \(H\to\mathbb F_2\) under
composition. It is onto since \(g_v\) reverses orientation. Its kernel
\(H_0\) acts regularly on \(P\). Any two lower endpoints are related
by a unique \(g_w\), which must preserve orientation. Thus \(f(P)\)
is an affine subspace of direction \(H_0\).

Fix \(w\in H_0\) and a row \(d\in D_w\). Its columns constitute all
of \(S_w\). Each lower pair \((u,g_w(u))\) in that row has a unique
upper partner \((u+\ell,g_w(u)+\ell)\) in the same row. This partitions
the columns into pairs \(\{s,s+2\ell\}\), with \(s\) coming from the
lower endpoints. A finite set of reals has at most one partition into
pairs at a fixed positive spacing. Its smallest remaining point must
pair with that point plus the spacing, and one repeats. Hence the set
of lower columns is the same in every row. On \(P\) the \(w\) group is
again a full rectangle. This holds for every realized shift on \(P\),
so Theorem 4 gives \(T(P)=|P|^3\) for its inherited labelling.

Induct on \(h\), retaining that the labels of the cube have the form
\(x_0+\sum_i e_i v_i\) for a basis of their direction space. The
induction gives this assertion on \(P\) with a basis of \(H_0\).
Adjoining \(\ell\) to the list of real generators adds \(v\) to the
label basis, since \(f(u+\ell)=f(u)+v\) and \(v\notin H_0\).
In particular all subset sums are distinct. If two vectors of digits
in \(\{0,1,2\}^r\) have equal real sums, express each as a sum of two
binary words. Preservation of the corresponding pair sum and label
basis independence imply that the digit vectors agree modulo two.
Halving their difference gives coefficients in \(\{-1,0,1\}\) with
zero real sum. Distinctness of the subset sums forces all of these
coefficients to vanish. This proves (8).

**Proof of sufficiency.** Under (8) a sum determines its digit sums,
and a signed difference determines its digit differences by adding
one to each coefficient. For a pair whose binary words differ in
\(k\) coordinates there are \(2^k\) ordered representations of its
sum and \(2^{r-k}\) of its difference. Their product is \(2^r=h\).
The binary digits themselves supply the required labelling. ∎

For example, the base-three digit cubes attain (6) at every pair.
For \(C=\{0,1,3\}\) with labels \(0,1,2\) written as binary words,
\(T(C)=\sum n_w^2=21<27\). For \(C=\{0,1,4,10\}\) with labels
\(0,1,2,3\), all unordered real pair sums are distinct. Here
\(T(C)=40<64=\sum n_w^2\). These two inputs separate the two
nonnegative terms in (7).

**Sharpness for reflected sets.** Suppose \(C=A=u-A\) is nonempty, so
all \(N\) points have distinct labels. For a uniform ordered pair let
\(p_K\) be the probability that its signed gap has multiplicity greater
than \(K\sqrt N\), where \(K>0\). Reflection gives the same probability
for its sum, since \(r_A^+(s)=r_A^-(s-u)\) and \(b\mapsto u-b\)
permutes \(A\). Both events hold with probability at least \(2p_K-1\).
On their intersection the product exceeds \(K^2N\), while (6) bounds
its mean by \(N\). Consequently
\[
                    p_K\le \tfrac12(1+K^{-2}).                    \tag{9}
\]
The limiting half is sharp. On a full cube of dimension \(r\), the
gap multiplicity is \(2^Z\) for \(Z\) binomial with parameters
\(r,1/2\). The threshold in its exponent is \(r/2+\log_2 K\).
The largest binomial mass is \(O(r^{-1/2})\). Indeed, for \(r=2k\)
it is \(\prod_{i=1}^k(1-1/(2i))\le(k+1)^{-1/2}\), by taking logs
and summing reciprocals. Adding one independent bit cannot increase
the largest mass. Symmetry and the bounded displacement of the cutoff give
\(p_K\to1/2\) for every fixed \(K>0\). Thus the iterated limit,
first in dimension and then in \(K\), equals \(1/2\) on these cubes.

## 5. A progression-free family in the middle energy range

There are centrally symmetric integer sets \(P_j\) in the middle
energy range on which the binary restriction maximum is \(o(|P_j|)\)
even though the largest progression-free subset is \(P_j\) itself.
The same conclusion survives adding \(o(|P_j|)\) outliers that make
both ambient supports larger than \(|P_j|^{3/2}\).

In dimension \(j\), take a most numerous level of
\(\sum_i x_i^2\) in \(\{-1,0,1\}^j\), and encode the vectors by
\(\sum_{i=0}^{j-1}x_i5^i\). Call this set \(P\), with \(n=|P|\).
There are \(j+1\) levels, so \(n\ge3^j/(j+1)\). A signed digit
vector in \(\{-2,-1,0,1,2\}^j\) has unique base-five encoding,
by adding the common all-twos vector. Hence pair-sum equalities hold
coordinatewise and \(|P-P|=|P+P|\le5^j\). The level is centrally
symmetric, and strict convexity of the squared Euclidean norm rules
out every nonconstant three-term progression. This uses the same
level-set construction as the accepted base-16 example.
[Digit levels and energy, §6](../../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

Write \(E(P)=\sum_d r_P^-(d)^2\). Cauchy–Schwarz gives
\(E(P)\ge n^4/5^j\). The one-coordinate difference multiplicities
on the full ternary alphabet are \(1,2,3,2,1\), so the energy of its
whole \(j\)-fold product is \(19^j\). Thus \(E(P)\le19^j\). Since
\(25<27\) and \(19<27\), we have \(5^j=o(n^{3/2})\),
\(E(P)/n^{5/2}\to\infty\), and \(E(P)/n^3\to0\). Gaps of
multiplicity at most \(K\sqrt n\) carry at most \(K\sqrt n\,5^j=o(n^2)\)
pairs for each fixed \(K\). In this example (4) with \(D=P-P,\ u=0\)
even gives \(d_2(B)\le5^{2j/3}=o(n)\) for every \(B\subseteq P\).
The accepted unweighted cubic bound gives the same estimate here.
Conversely, signed digits modulo every prime \(p\ge3\) distinguish
all \(n\) points and preserve equal sums, so \(d_p(P)=n\).
[Odd-characteristic modular test, §4](../../lower-middle-energy/NOTES.md#4-a-test-for-general-inputs-over-a-prime-field)

For the outlier variant put \(m=\lfloor n^{3/4}\rfloor\), choose an
integer \(J\ge\max_{a\in P}|a|\), and adjoin
\((4J+1)5^i\) for \(0\le i<m\), obtaining \(A\). In any equal pair
sums the difference between the core contributions has absolute value
at most \(4J\). It is divisible by \(4J+1\), hence zero. Base-five
uniqueness then identifies the outlier indices with multiplicities.
All equalities involving an outlier are trivial, so \(A\) remains
progression-free. The \(mn\) sums of one core point with one outlier
are distinct, as are the \(mn\) positive differences obtained by
subtracting a core point from an outlier. Thus the ambient bound
\(h^3\le|A-A||A+A|\) has a right side larger than \(|A|^3\) for
sufficiently large \(j\).

The pairs touching an outlier number \(O(m|A|)=o(|A|^2)\).
Multiplicity can only increase for a core gap, so \(A\) also satisfies
the popular-difference hypothesis. Indeed \(\sqrt{|A|}/\sqrt n\to1\),
so doubling any fixed cutoff \(K\) suffices on the core for large \(j\).
The energy is at least \(E(P)\) and at most \(E(P)+4m|A|^2\), by
specifying one outlier and two other entries of a quadruple. This
keeps \(A\) in the same middle range. Its core is contained in
\(A\cap(-A)\), so (5) gives \(\max_{B\subseteq A}d_2(B)=o(|A|)\).
Quantitatively, restricting any section to \(P\) gives
\(h\le m+5^{2j/3}\). Every odd prime still distinguishes all points
by extending the digit labelling with independent labels for the outliers.

These conclusions identify a structural obstruction to the binary test.
The odd-characteristic test succeeds on the example. A fixed gain over
the universal Sidon coefficient for arbitrary popular-difference inputs
remains open. The October sidon-palomar report contains the earliest
proof of \(2/(3\sqrt3)\) in the offline collection and gives the
odd-characteristic symbol construction. Park also proves the universal
coefficient. Literature checking was limited to that collection.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) ·
[October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L752-L794) ·
[Park](https://doi.org/10.5281/zenodo.24528338)

Bailleul and Riblet combine cyclic compression with a Singer covering
for the earlier lower bound. Phal and Gemini give the upper bound
strictly below \(\sqrt N\) for the guaranteed Sidon size. [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) ·
[Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Reproduction

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check_weighted_pairs.py
scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckWeightedPairs.lean
~~~

The checker uses integer arithmetic and directed rational bounds for
square roots. It enumerates scalar binary labellings to determine which
small sources admit an injective label map. Every section of every
restriction of \(A\subseteq\{0,\ldots,8\}\) occurs among the resulting
\(C\subseteq A\). The checker counts sextuples directly and tests the
ambient quantities at all attained product thresholds. It also checks
the reflection injection for every signed gap mask on a five-point
ambient set, including masks which distinguish \(d\) from \(-d\).
On all 65,535
nonempty subsets of the four-digit cube,
successive pairing at the smallest step recognizes exactly the
equality cases. The checker also verifies the most numerous signed
digit levels and their outlier extensions through dimension six.
[Exact checker](check_weighted_pairs.py)

The root-import Lean checks recover the absolute-value form (1),
specialize the product and reflection bounds to labels computed on
an intermediate restriction, and evaluate \(T(C)\) at the empty set
and the three nonempty examples above, obtaining \(0,21,40,64\).
[Root-import fixture and axiom checks](CheckWeightedPairs.lean)
