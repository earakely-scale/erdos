# A binary modular test for Sidon subsets

Let \(s(A)\) be the largest size of a Sidon subset of a finite real set
\(A\), with repeated summands included. For \(B\subseteq A\), write
\(d_2(B)\) for the number of distinct point labels in its modular Freiman
space over \(\mathbb F_2\). For every such restriction,
\[
 s(A)\ \ge\ c\sqrt{d_2(B)},\qquad
 c=\frac{1-x}{\sqrt{-\log x}}=0.5845445142\ldots,\qquad
 x+x^2+x^3=1,\quad 0<x<1.                                      \tag{1}
\]
Consequently a sequence approaching the known universal coefficient
\(2/(3\sqrt3)\) must have \(\max_{B\subseteq A}d_2(B)/|A|\) at most
\(0.4335718213\ldots+o(1)\). Lean checks both projection bounds in §1, the weak
Sidon cubic and the strict extraction from a given plane map in §2, and the
pair-count and restriction bounds in §4.
A 17-point example over \(\mathbb F_4\) verifies the extraction with
a repeated label. Lean also proves the dyadic bound (4), the optimized finite
bound (1), and the finite gain and limsup in Corollary 4. Lean and the exact
checker both certify the rational endpoints for the density cap. The dyadic
sharpness assertion in Theorem 3 has a paper proof.
[Binary projection bounds](../../../../ErdosSwarm/Erdos530BinaryProjection.lean) ·
[Cubic and extraction](../../../../ErdosSwarm/Erdos530BinaryCubic.lean) ·
[Four-element field example](../../../../ErdosSwarm/Erdos530BinaryCubicExample.lean) ·
[Accepted definition of the point labels](../../../../ErdosSwarm/Erdos530SymbolSpace.lean) ·
[Earlier tests in odd characteristic](../../lower-synthesis/NOTES.md)

## 1. Choosing the kernel

**Theorem 1.** Let \(X\) have \(h\) elements in a finite binary vector space
\(V\) of size \(v\), and let \(m=2^k\), \(k\ge0\). There is a linear map
\(L:V\to\mathbb F_2^k\) such that
\[
 |L(X)|\ \ge\ m(1-e^{-h/m}).                                    \tag{2}
\]
When \(v\ge m\) one can take \(L\) surjective and has the stronger bound
\[
 1-|L(X)|/m\ \le\ (1-h/v)^{v/m}.                                \tag{3}
\]

**Proof.** Suppose first that \(v\ge2\). For each nonzero \(z\in V\),
let \(H_z\) count the cosets of \(\{0,z\}\) contained in \(V\setminus X\).
Each unordered pair of distinct missing points occurs in exactly one such
coset, for \(z\) equal to the sum of the pair. For \(t=v-h\) this gives
\[
 \sum_{z\ne0}H_z=\binom{t}{2},\qquad
 \frac{1}{v-1}\sum_{z\ne0}\frac{H_z}{v/2}
 =\frac{t(t-1)}{v(v-1)}\ \le\ (t/v)^2 .
\]
Choose a direction attaining at most this average. In the quotient its
image misses a fraction at most the square of the previous missing
fraction. Repeat on the actual image in the quotient. After
\(\log_2(v/m)\) choices, composition with coordinates on the final
quotient gives (3). This includes \(v=m\) with no choices. Now
\((1-h/v)^{v/m}\le e^{-h/m}\). For \(v<m\) a linear injection retains all
\(h\) points, and \(1-e^{-h/m}\le h/m\). The argument includes the empty
set and the zero-dimensional space. ∎

The Lean proof of (2) and (3) uses one binary coordinate. Write
\(A_0,A_1\subseteq U\) for the missing slices of \(X\subseteq U\times\mathbb F_2\).
For the surjective map \((u,b)\mapsto u+bz\), the missed cells are
\(A_0\cap(z+A_1)\). Their average count over \(z\in U\) is
\(|A_0||A_1|/|U|\). Division by \(|U|\) and the arithmetic-geometric
mean inequality give the required square. In the six-dimensional example
\(x_0x_1+x_2x_3+x_4x_5=1\), Lean counts 28 points. For a four-dimensional target,
(3) gives \(|L(X)|\ge 58975/4096>14\), hence at least 15 occupied cells. Keeping the first
four coordinates fills all 16 cells on this example.
[Root-import examples and axiom checks](CheckBinaryProjection.lean)

Choosing the direction matters. For \(X=V=\mathbb F_2^4\), the mean
image size over all linear maps \(V\to V\) is \(654811/65536<10\).
The target in (2) is \(16(1-e^{-1})>10\), and the identity map attains
16. The checker enumerates all 65,536 maps.

## 2. Lifting a binary cubic

For a finite set \(B\) the modular space \(V_2(B)\) has one generator
\(u_b\) per point and a relation \(u_b+u_{b'}=u_e+u_{e'}\) for every
source equality \(b+b'=e+e'\). The span is taken over \(\mathbb F_2\),
including all source equalities involving doubles. Thus every linear
image of the labels preserves source equalities. This is the binary
specialization of the accepted symbol space. The October sidon-palomar
report uses the odd-characteristic quotient and a parabola in its
modular separation criterion.
[Point classes and their universal property](../../../../ErdosSwarm/Erdos530SymbolSpace.lean) ·
[October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L752-L794)

**Theorem 2.** For \(0\le h\le d_2(B)\) and every \(q=2^a\), \(a\ge0\),
\[
                    s(A)\ \ge\ q(1-e^{-h/q^2}).                    \tag{4}
\]
For \(a\ge1\), any sum-preserving map \(g:B\to\mathbb F_q^2\) gives
a Sidon subset of \(B\) of size at least \(|g(B)|/q\).

**Proof.** For \(a\ge1\) partition the plane into the \(q\) vertical
translates \(T_c=\{(t,t^3+c):t\in\mathbb F_q\}\). Each off-diagonal
pair from \(T_c\) has nonzero first-coordinate sum \(w\). Its second
coordinate sum is \(y=t^3+u^3\). The identity
\[
 (t+u)^3=t^3+u^3+tu(t+u)
\]
in characteristic two recovers \(tu=(w^3+y)/w\). The unordered pair
\(\{t,u\}\) is determined by the roots of \(Z^2+wZ+tu\).
All diagonal pairs have label sum zero.

Choose a translate meeting at least \(|g(B)|/q\) distinct occupied cells,
and one source point in each of these cells. For an equality of two
source pair sums, the corresponding label sums agree. If one pair
uses distinct points its two cells are distinct, so its sum is nonzero.
The other pair also has distinct cells, and the cubic identity recovers
the same two cells. The chosen representatives then agree as unordered
pairs. In the remaining case the source equality has the form
\(2b=2e\), which gives \(b=e\) in \(\mathbb R\). This proves the
extraction assertion and also works in any abelian group with injective
doubling.

Choose \(h\) distinct symbols and apply Theorem 1 to them with
\(m=q^2\). The additive space of \(\mathbb F_q^2\) has binary dimension
\(2a\), so the composition with the source labels is a map \(g\) as
above. There are at least \(q^2(1-e^{-h/q^2})\) occupied cells. For
\(a=0\), the right side of (4) is \(1-e^{-h}\). A singleton suffices
when \(h>0\), and the empty set suffices for \(h=0\). ∎

## 3. The dyadic coefficient

**Theorem 3.** Inequality (1) holds. The constant \(c\) is also the
infimum, over positive integers \(h\), of the best coefficient in (4)
after optimizing over \(q=1,2,4,\ldots\).

**Proof.** Write \(f(\lambda)=(1-e^{-\lambda})/\sqrt{\lambda}\).
The normalized right side of (4) is \(f(h/q^2)\). Its derivative has
the sign of \(1+2\lambda-e^\lambda\). This function is strictly concave,
vanishes at zero, starts with positive derivative, and tends to
\(-\infty\). Thus \(f\) increases to one maximum and then decreases.
Put \(a_0=-\log x\), where \(x\) is the unique root in \((0,1)\) of
\(x+x^2+x^3=1\). We have
\[
 f(a_0)=f(4a_0)
 \quad\Longleftrightarrow\quad
 2(1-x)=1-x^4
 \quad\Longleftrightarrow\quad
 1=x+x^2+x^3 .
\]
It follows that \(f\) is at least \(c=f(a_0)\) throughout
\([a_0,4a_0]\). Since \(x>1/2\), we have \(0<a_0<1\). For every
integer \(h\ge1\) there is a \(q=2^j\), \(j\ge0\), with
\(a_0\le h/q^2<4a_0\). At either endpoint the score equals \(c\).
Taking \(h=d_2(B)\) proves (1). For \(d_2(B)=0\) use the empty set.
The cases \(d_2(B)=1,2\) are exactly the positive integers below
\(4a_0\). A singleton proves (1) in both cases since \(2c^2<1\).

For sharpness take \(h_j=\lceil a_0\,4^j\rceil\). At \(q=2^j\) and
\(2^{j-1}\) the two loads tend to \(a_0\) and \(4a_0\). The maximum
of \(f\) lies strictly between these endpoints. For all sufficiently
large \(j\), larger powers of two decrease the score from the first
load, and smaller powers decrease it from the second. Both displayed
scores tend to \(c\). The checker certifies
\(0.5845445142<c<0.5845445144\). ∎

The Lean proof of (1) uses the variable \(y=\sqrt h/q\).
Writing \(b=\sqrt{-\log x}\), the curve \(1-e^{-y^2}\) agrees with
\(cy\) at \(b\) and \(2b\). Its second derivative is
\((2-4y^2)e^{-y^2}\le0\) throughout this interval, since \(b^2\ge1/2\).
Concavity gives the bound at every intermediate scale. The root-import
examples also verify the decimal enclosure for \(c\) using rational
polynomial signs and degree-13 Taylor sums.
[Lean proof of (4) and (1)](../../../../ErdosSwarm/Erdos530BinaryRestriction.lean) ·
[Root-import examples](CheckBinaryRestriction.lean)

**Corollary 4.** If \(|A|=N\to\infty\) and \(s(A)/\sqrt N\to
c_0=2/(3\sqrt3)\), then
\[
 \limsup_{N\to\infty}\ \max_{B\subseteq A}\frac{d_2(B)}N
 \ \le\ \frac{4}{27c^2}\ \in\ (0.4335718212,0.4335718214).
\]
For every \(\varepsilon>0\), if a restriction \(B\subseteq A\) satisfies
\(d_2(B)\ge (4/(27c^2)+\varepsilon)N\), extraction in \(B\) gives a
strict Sidon subset \(S\subseteq B\) with
\(|S|\ge\sqrt{4/27+c^2\varepsilon}\sqrt N\).
Choose a restriction attaining \(D(A)=\max_{B\subseteq A}d_2(B)\).
Squaring (1) gives \(c^2 D(A)\le s(A)^2\). Once \(N>0\), division by
\(c^2N\) bounds \(D(A)/N\) by \((s(A)/\sqrt N)^2/c^2\), whose limit is
\(4/(27c^2)\).

The additive energy of the binary labels improves this bound. If \(h>0\)
distinct labels have \(E\) ordered equalities of two pair sums, extraction
gives \(s(A)\ge c\sqrt{(1+(E/h^3)^2/64)h}\). On a sequence approaching
\(2/(3\sqrt3)\), any such sections whose density tends to \(4/(27c^2)\)
must have \(E/h^3\to0\). [Energy-dependent projection and extraction](ENERGY_PROJECTION.md)

Lean proves the finite gain, takes both maxima over powersets in the
sequence theorem, and certifies the displayed interval. The root-import
examples include the empty set and
\(A=\{0,1,2,3\}\), where deleting \(2\) gives three binary classes and
attains \(D(A)=3\). In \(A\), the relations \(0+2=1+1\) and \(1+3=2+2\)
leave at most two classes.
[Lean proof and rational bounds](../../../../ErdosSwarm/Erdos530BinaryDensity.lean) ·
[Root-import checks](CheckBinaryDensity.lean)

The earlier fixed-characteristic
tests give caps \(343/486\) for \(d_3\) and \(1331/1350\) for \(d_5\).
Each cap concerns the labels computed over its own field.
[Earlier restriction tests and constants](../../lower-synthesis/NOTES.md)

## 4. Difference and sum multiplicities

**Theorem 5.** Let \(C\) be any \(h\) points of \(B\) with distinct binary
symbols. For finite sets of real differences \(D\) and sums \(S\),
\[
 \#\{(a,b)\in C^2:a-b\in D,\ a+b\in S\}
       \ \le\ \sqrt{h\,|D|\,|S|}.                                  \tag{5}
\]
In particular \(d_2(B)^3\le |A-A|\,|A+A|\) on every restriction.

Lean verifies (5) for every injective labelling into a binary vector space
that preserves equal pair sums, including doubles. It also verifies the
restriction bound with the symbols computed on \(B\).
[Lean proof](../../../../ErdosSwarm/Erdos530BinaryPairCount.lean) ·
[Equality examples](CheckBinaryPairCount.lean)

**Proof.** We may intersect \(D,S\) with \(C-C,C+C\), respectively.
Each realized sum \(a+b\) determines a label \(w=u_a+u_b\). Each signed
difference \(a-b\) also determines this same label. Indeed \(a-b=e-f\)
gives \(a+f=e+b\), hence \(u_a+u_b=u_e+u_f\) in characteristic two.
Let \(D_w,S_w\) consist of the values with label \(w\), and let \(n_w\)
count the ordered pairs on the left of (5) with that label. After
choosing \(a\in C\), the label \(u_b=w+u_a\) determines at most one
\(b\in C\). Hence \(n_w\le h\). Also \(n_w\le |D_w|\,|S_w|\), since the
real sum and signed difference recover the ordered pair. Multiplying
the two bounds, taking square roots and summing by Cauchy–Schwarz
gives (5). Take one representative of each symbol and use \(D=A-A\),
\(S=A+A\) to get the last assertion, including the empty case. ∎

Equality in (5) occurs for every such \(C\) with \(D=\{0\}\) and
\(S=\{2a:a\in C\}\). The counted pairs are the \(h\) diagonal pairs.

For \(N=|A|\), let \(r_A^-(t)\) and \(r_A^+(s)\) count ordered pairs of
the indicated difference or sum. Suppose \(N\to\infty\) along a sequence
and, for each fixed \(K>0\), only \(o(N^2)\) ordered pairs of \(A\) have
\(r_A^-(a-b)\le K\sqrt N\). Then for every fixed \(\varepsilon>0\),
uniformly over all restrictions \(B\) and all \(C\subseteq B\) whose
symbols in \(V_2(B)\) are distinct,
\[
 \#\{(a,b)\in C^2:r_A^+(a+b)\ge\varepsilon\sqrt N\}=o(N^2).
\]
Indeed the sets of differences and sums meeting the two thresholds have
sizes at most \(N^{3/2}/K\) and \(N^{3/2}/\varepsilon\), respectively,
by counting ordered pairs in \(A\). Equation (5) bounds the number
meeting both thresholds by \(N^2\sqrt{h/N}/\sqrt{K\varepsilon}\).
The other pairs cost \(o_K(N^2)\). Take the limsup for fixed \(K\)
and then let \(K\to\infty\). For every fixed \(\alpha,\varepsilon>0\)
and all \(|C|\ge\alpha N\), the proportion in \(C^2\) of pairs at sums
of global multiplicity at least \(\varepsilon\sqrt N\) therefore tends
to zero.
[Popular-difference hypothesis, §6](../../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

For a section \(C\) of size \(h\), a weighted form of (5) controls the
product of the two ambient multiplicities. With intrinsic multiplicities,
\(\sum_{a,b\in C}r_C^-(a-b)r_C^+(a+b)\le h^3\), with equality on
nonempty sets exactly for additive binary cubes whose two-fold digit
sums are distinct. Under the popular-difference hypothesis above,
\(\sup_{B,C,t}|C\cap(t-A)|=o(N)\). Lean verifies the
weighted, sextuple and finite reflection estimates. The equality
classification and asymptotic reflection bound have paper proofs.
[Weighted bounds, equality cases and reflected sets](WEIGHTED_PAIRS.md)

## 5. Sharpness on the modular space of a real set

**Theorem 6.** There are finite integer sets \(A_j\) of sizes \(N_j\to\infty\)
with \(d_2(A_j)=N_j\) for which
\[
 \sup_{q,g}\frac{|g(A_j)|}{q\sqrt{N_j}}\longrightarrow c .        \tag{6}
\]
Here \(q\) ranges over all powers of two at least two, and \(g\) over
all sum-preserving maps from the whole \(A_j\) to \(\mathbb F_q^2\).
Thus (6) optimizes the average over vertical translates of the cubic.
For maps whose image affinely spans the whole plane over \(\mathbb F_2\),
even the best individual translate of the cubic has at most
\((c+o(1))\sqrt{N_j}\) occupied cells on these sets. The sets may
simultaneously be chosen with \(s(A_j)\gg N_j^{2/3}\).

**Proof.** Set \(r=3j,\ V=\mathbb F_2^r,\ v=2^r,\ h=\lceil a_0 4^j\rceil\).
Realize a binary word \(u\) as the integer \(\sum_i u_i3^i\). Sums of two
words have no ternary carries, so reduction of digit sums modulo two
gives a sum-preserving, injective binary labelling on any subset.
Split the bits into two blocks of sizes \(\lfloor r/2\rfloor\) and
\(\lceil r/2\rceil\). Plant both complete coordinate subspaces on those
blocks, with the other block zero. Their union \(P\) has size
\(O(\sqrt v)=O(h^{3/4})\). Independently include each word of \(V\) in
\(X\) with probability \(p=h/v\), and let \(A_j\) encode \(P\cup X\).
Since \(\operatorname{Var}|X|\le h\), the event
\(\big||X|-h\big|\le h^{2/3}\) has probability tending to one.
On that event \(N_j=h+O(h^{3/4})\).

Every sum-preserving binary labelling \(g\) of this integer set extends
to an affine binary map on \(V\). On each planted subspace remove one
nonzero bit \(e_i\) of \(u\) at a time. The integer relation
\(u+0=(u-e_i)+e_i\), written in digit coordinates, shows inductively
that \(g(u)=g(0)+\sum_{i:u_i=1}(g(e_i)-g(0))\). For a word of \(X\),
the same relation with its two disjoint blocks gives this formula on
all of \(A_j\). Conversely, all affine binary maps preserve source
equalities by carry-freeness. In particular \(d_2(A_j)=N_j\).
This use of planted axes preserves the individual binary labels.
[Earlier two-axis construction and its affine relations](../../lower-middle-energy/NOTES.md#6-what-a-decomposition-would-still-need-to-prove)

Fix a surjective affine map to \(m=q^2\le v\) cells. In each cell there
are \(v/m\) independent chances of inclusion in \(X\). The occupancy
indicators of the cells are independent with common mean
\(\pi_m=1-(1-p)^{v/m}\). Uniformly in \(m\),
\[
 0\le\pi_m-(1-e^{-h/m})=O(p).
\]
Indeed \(0\le -\log(1-p)/p-1\le p/(1-p)\), and
\(e^{-\lambda}(1-e^{-u\lambda})\le u\lambda e^{-\lambda}\le u\)
for \(u,\lambda\ge0\). For a fixed translate of the cubic the hit count
is a sum of \(q\) such indicators. Hoeffding's inequality gives probability
at most \(\exp(-2h^{7/8}/q)\) that it exceeds \(q\pi_m+h^{7/16}\).
There are at most \(m^{r+1}\) affine maps and \(m\) translates per plane,
and \(O(\log v)\) choices of \(q\). Since \(q\le\sqrt v=O(h^{3/4})\),
the union bound tends to zero. Also \(q\,O(p)=O(h^{1/4})\).
Consequently the hit count for \(X\) is at most
\(q(1-e^{-h/q^2})+o(\sqrt h)\) uniformly over all these choices.

The image of either planted axis lies in a binary affine subspace of
size at most \(2^{\lceil r/2\rceil}=O(h^{3/4})\). If \(z\) points of a
translated cubic lie there, their \(\binom z2\) distinct nonzero pair
sums lie in its direction space, by the cubic identity of Theorem 2.
Thus the two axes together add only \(O(h^{3/8})\) hits, uniformly.
The dyadic optimization in Theorem 3 at this \(h\) proves the assertion
for the best translate of every surjective map. The axes contain zero
and all unit vectors, so surjectivity of the affine extension is
equivalent to the stated affine span condition.

For any \(m\le v\), the kernel of a rank-deficient map contains a
subspace of codimension \(\log_2 m\). The quotient by that subspace is
a surjective map to \(m\) cells refining the original fibres. Its image
on \(A_j\) has at least as many cells. The average of the \(q\) vertical
hit counts is the occupied count divided by \(q\), so the same upper
bound applies to this average for every map. For \(m>v\) use
\(N_j/q\le N_j/\sqrt v=o(\sqrt{N_j})\). This gives the upper bound in
(6) on events of probability tending to one. For the lower bound use
(2) with the \(N_j\) distinct labels and the two powers \(2^j,2^{j-1}\)
in Theorem 3. Their loads tend to \(a_0,4a_0\) since \(N_j/h\to1\).

To bound \(s(A_j)\) from below, the whole ternary digit cube has \(6^r\)
ordered equal pair sums, with six bit choices per coordinate. It has no
nonconstant three-term progression, so each equality beyond the two
trivial pairings uses four distinct words. Let \(Q(X)\) count these
nontrivial ordered equalities. Then
\[
 \mathbb E Q(X)=p^4(6^r-2v^2+v)=o(h^2),
\]
since \(p^4 6^{3j}=O((216/16)^j)\) and \(h^2\asymp 16^j\).
With probability tending to one \(Q(X)\le h^2\) as well. From this
realized \(X\), sample each point with probability \(1/(2h^{1/3})\).
The expected size minus the expected number of surviving nontrivial
equalities is at least
\((1/2-1/16-o(1))h^{2/3}\). Some sample attains this difference, and
deleting one point per remaining equality gives a Sidon subset of
\(A_j\). Choosing one simultaneous outcome for each sufficiently large
\(j\) proves the assertions. ∎

The construction bounds a whole-set projection test. Passing to a
restriction can change the modular relation space. Estimating a best
individual translate for a rank-deficient map also requires control of
its intersection with that particular image subspace.

## 6. An obstruction on full rows

**Proposition 7.** Write \(r_3(A)\) for the largest size of a subset of
\(A\) containing no nonconstant three-term progression. Then
\(\max_{B\subseteq A}d_2(B)\le r_3(A)\). In particular, on the accepted
binary-row family \(A_k=\{2L\,2^i+j:0\le i<k,\ 0\le j<L\}\) with
\(L=k^2\), this maximum is \(o(|A_k|)\), although almost every pair
has gap multiplicity greater than \(K\sqrt{|A_k|}\) for every fixed
\(K>0\), and \(s(A_k)\sim\sqrt{|A_k|}\).

**Proof.** Choose one representative of each distinct symbol of a
restriction. Any progression \(b+e=2z\) among the representatives gives
\(u_b+u_e=2u_z=0\), so \(u_b=u_e\) and \(b=e=z\). Each of the \(k\)
rows contributes at most \(r_3(\{0,\ldots,L-1\})\) representatives.
Roth's theorem makes the row bound \(o(L)\). For the gap assertion write
\(N=kL=k^3\). There are at most \(2L(1+k^2)=O(N^{4/3})\) signed gaps,
so gaps of multiplicity at most \(K\sqrt N\) carry
\(O_K(N^{11/6})=o(N^2)\) pairs. The accepted row theorem gives the
stated Sidon asymptotic, and its energy calculation gives
\(E(A_k)\sim(4/3)N^{8/3}\). Hence this is an example in the middle
energy range. ∎
[Binary-row maximum](../../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family) ·
[Energy and gap counts](../../lower-synthesis/NOTES.md) ·
[Roth bound for finite rows](../../../../ErdosSwarm/Erdos530Progression.lean)

Given a sum-preserving binary labelling, Lean proves that choosing one
point per label gives a progression-free set when doubling is injective. Applying this
to the symbols computed on \(B\subseteq A\) gives \(d_2(B)\le r_3(A)\),
in particular over the integers and the reals. For natural-number sets
covered by a finite family \(P\) of length-\(L\) rows with positive steps,
Lean proves \(d_2(B)\le |P|\,r_3(\{0,\ldots,L-1\})\), allowing overlaps
and empty covers. At \(L=8\) the factor is four. The restriction
\(\{0,1,3,4\}\) attains it on a single row, as its two ternary digits give
an injective, sum-preserving map to \(\mathbb F_2^2\). The asymptotic
\(o(|A_k|)\) estimate then follows on paper from Roth's theorem.
[Lean proof](../../../../ErdosSwarm/Erdos530BinaryRoth.lean) ·
[Root-import examples and axiom checks](CheckBinaryRoth.lean)

The binary test supplies one sufficient condition for a gain over
\(c_0\). Deriving a fixed gain for every middle-range source with popular
differences remains open. The October report contains the earliest
universal \(c_0\) bound in the offline collection. Park also proves that
coefficient. Bailleul and Riblet give a cyclic compression and Singer
covering argument, and Phal and Gemini study the upper bound.
A wider literature and priority check was unavailable offline.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) ·
[Park](https://doi.org/10.5281/zenodo.24528338) ·
[Bailleul–Riblet](https://arxiv.org/abs/2605.03181) ·
[Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Reproduction

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check.py
scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckBinaryProjection.lean
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckBinaryRestriction.lean
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckBinaryDensity.lean
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckBinaryPairCount.lean
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckBinaryRoth.lean
~~~

The checker enumerates every subset in binary dimensions zero through
four. It counts the missed cosets for every direction and tests (3) on
the iterated quotient for each target dimension. It enumerates the
off-diagonal cubic sums over \(\mathbb F_2,\mathbb F_4,\mathbb F_8\) and
\(\mathbb F_{16}\). On the eight-point ternary digit cube and the
nine-point grid \(\{i+5j:0\le i,j\le2\}\), it enumerates all binary
linear maps on the digit parities into the planes of orders two and four,
all vertical translates and every choice of source representatives.
All 28,582 sections pass the integer pair-sum test with repeated summands.
For four binary representatives the checker counts the pairs in (5)
for all 262,144 choices of \(D,S\).
On 523 planted-axis sets through dimension four the modular quotient has
the predicted dimension and distinct point labels. In dimension three
the checker also enumerates all scalar labellings allowed by the integer
relations. It verifies the binomial hit distribution on all 256 samples
in the three-bit space and all 84 surjective map and vertical translate
pairs for the four-cell plane. The binary class bound by \(r_3\) is
checked on every restriction of all 1,024 subsets of \([0,10)\).
Rational polynomial signs and Taylor bounds for the exponential certify
both constants.
[Exact checker](check.py)
