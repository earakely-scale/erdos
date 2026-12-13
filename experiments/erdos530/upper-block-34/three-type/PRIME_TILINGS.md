# Exact shift-2 tilings at prime block sizes

**Theorem.** Let \(p\) be a prime, let \(G\) be an abelian group of order
\(3p^2\), and let \(A,X,Y\subseteq G\) each have \(p\) elements. Suppose
all the ordered nonzero differences within \(A\), within \(X\), and
within \(Y\) are distinct in the combined list. Then
\[
        |(X-A)\cup(A-X)\cup(Y-A)|\le 3p^2-1 .
\]
In particular this holds in \(C_3\times\mathbb F_p^2\) for every prime
\(p\ne3\). The cyclic case was proved previously for every block size.
The proof below covers every group at prime size on paper. The integer
computations at the end check the argument independently. [Cyclic theorem](EXACT_CYCLIC.md)

Write \(k=|A|=|X|=|Y|\). The internal difference hypothesis is condition
(i) of the three-type subsystem \((04)|2|6\) of Erdős problem #530.
An *exact tiling* (T) means that each element of \(G\) occurs once in
the three lists \(x-a,\ a-x,\ y-a\), with all ordered choices of the
two summands. At \(|G|=3k^2\) the lists have exactly \(|G|\) entries, so
full coverage is equivalent to (T). [Three-type model, Lemma 1](NOTES.md#2-exact-conditions)

## The character forced by an exact tiling

For sets \(S,T\), let \(r_{S-T}(g)\) count pairs \((s,t)\) with
\(s-t=g\). Under (T), \(X\) and \(Y\) are disjoint, since a shared
point would duplicate \(x-a=y-a\). Set \(W=X\cup Y\) and
\[
 f=r_{W-W}-r_{X-X}=r_{Y-Y}+r_{X-Y}+r_{Y-X}.
\]
Then \(f(0)=k\) and \(f(g)\le3\) for \(g\ne0\). Indeed, (i) bounds
the first summand by one off zero. A repeated cross difference would
give a common nonzero internal difference of \(X\) and \(Y\).
For a character \(\chi\), write \(\widehat S=\sum_{s\in S}\chi(s)\).
At every nontrivial character (T) gives
\[
       \widehat W\,\overline{\widehat A}
         +\widehat A\,\overline{\widehat X}=0 .
\]
If \(\widehat A\ne0\), taking absolute values gives
\(\widehat f=|\widehat W|^2-|\widehat X|^2=0\).
These are the finite-group identities used in the cyclic proof.
[Exact tiling and the difference counts](EXACT_CYCLIC.md#the-value-at-zero-and-the-shift-operators)

Now let \(G=C_3\times H\), where \(H\) is a finite abelian \(p\)-group
and \(p\ne3\). Assume \(k>3\) and \(3\nmid k\). Some character
nontrivial on \(C_3\) must have \(\widehat f\ne0\). Otherwise Fourier
inversion would make \(f\) constant on every coset of \(C_3\times\{0\}\),
whereas \(f(0)=k>3\) and \(f((1,0))\le3\). At this character
\(\widehat A=0\). Its restriction to \(H\) is also nontrivial. Indeed,
writing \(n_r=|A\cap(\{r\}\times H)|\) and \(\omega=\chi((1,0))\), a
zero at a pure order-three character would give
\(n_0+n_1\omega+n_2\omega^2=0\), hence \(n_0=n_1=n_2\) and \(3\mid k\).
Thus (i) and (T) force a zero at a character nontrivial on both factors.

## A mixed zero constrains all three layer sizes

**Lemma.** At such a mixed zero, \(n_0\equiv n_1\equiv n_2\pmod p\).
If \(k=p\), the character values on \(A\) form a regular \(p\)-gon,
all in a single \(C_3\) layer.

**Proof.** The restriction to \(H\) has order \(q=p^j\), \(j\ge1\).
Choose a primitive \(q\)-th root \(\zeta\) and write the value on \(h\)
as \(\zeta^{t(h)}\) with \(0\le t(h)<q\). In layer \(r\), collect the
phases in \(P_r(T)=\sum_{h:\,(r,h)\in A}T^{t(h)}\), so \(P_r(1)=n_r\).
The field \(\mathbb Q(\zeta,\omega)\) is the cyclotomic field of order
\(3q\), of degree \(\varphi(3q)=2\varphi(q)\) over \(\mathbb Q\).
Thus \(1,\omega\) are independent over \(\mathbb Q(\zeta)\). The zero
equation and \(\omega^2=-1-\omega\) imply
\(P_0(\zeta)=P_1(\zeta)=P_2(\zeta)\). Each difference of the
polynomials is divisible in \(\mathbb Z[T]\) by the monic polynomial
\[
       \Phi_q(T)=1+T^{q/p}+\cdots+T^{(p-1)q/p}.
\]
Evaluation at \(1\) gives the congruences.

At mass \(p\) their common residue is zero because \(p\ne3\).
Consequently the three counts are \(p,0,0\) in some order.
The one occupied layer has a polynomial \(P=\Phi_q Q\) of degree
less than \(q\). Since \(\deg Q<q/p\), its coefficients are the first
\(q/p\) coefficients of \(P\), and are nonnegative integers. Also
\(Q(1)=1\), so \(Q=T^u\) for some \(0\le u<q/p\).
The phases in that layer are exactly \(u+i(q/p)\) for \(0\le i<p\).
\(\square\)

The congruences also give a necessary condition at prime-power size
\(k=p^a>3\), \(p\ne3\), in every abelian group of order \(3k^2\).
Its \(3\)-primary part is \(C_3\), and all three layer counts of \(A\)
must be divisible by \(p\). For example, at \(k=25\) the counts
\((10,10,5)\) are possible for a vanishing character sum of that mass.

## The difference budget in one layer

For \(p\ge5\), the classification of finite abelian groups gives
\(G=C_3\times H\), with \(H=C_{p^2}\) or \(H=C_p\times C_p\).
An exact tiling would put all \(p\) points of \(A\) in one \(C_3\)
layer by the preceding lemma. Its \(p(p-1)\) distinct internal
differences use all but \(p-1\) nonzero elements of \(\{0\}\times H\).
Write \(x_r\) and \(y_r\) for the layer counts of \(X\) and \(Y\).
Every ordered pair of distinct elements from one layer of one of
these sets must use a different one of the remaining elements. Yet
\[
  \sum_{r=0}^2 \bigl(x_r(x_r-1)+y_r(y_r-1)\bigr)
   \ \ge\ 2p^2/3-2p\ >\ p-1.
\]
The first inequality is Cauchy–Schwarz with \(\sum x_r=\sum y_r=p\).
The second follows from \(2p^2-9p+3=p(2p-9)+3>0\).
This proves the theorem for \(p\ge5\).

In fact the difference budget uses only (i), and applies to each of
the three sets. For every such triple and each \(S\in\{A,X,Y\}\),
\(\widehat S(\chi)\ne0\) at every character nontrivial on \(C_3\).
For a mixed character this follows from the single-layer conclusion
of the lemma. For a pure order-three character it follows from
\(3\nmid p\).

## The two small primes

Negation exchanges \(X-A\) and \(A-X\). Under (T) their complement
\(Y-A\) is therefore symmetric. Zero would have two representations
if it belonged to either exchanged list, so it occurs once in
\(Y-A\). Translate the unique common point of \(A,Y\) to zero.

For \(p=2\) write \(A=\{0,a\}\), \(Y=\{0,y\}\).
The four elements of \(Y-A=\{0,-a,y,y-a\}\) are distinct by (i).
Neither \(-a\) nor \(y\) is self-inverse, since (i) distinguishes the
two orientations of each internal pair. Negation must fix a point
among the three nonzero elements and therefore fixes \(y-a\) and
exchanges \(-a\) with \(y\). This gives \(y=a\), contradicting
uniqueness at zero. This argument from the cyclic proof applies
in both abelian groups of order 12. [Two-point argument](EXACT_CYCLIC.md#proof-of-the-theorem)

**Three-point lemma.** In an abelian group of odd order, let \(A,Y\)
be centered three-point Sidon sets with disjoint nonzero internal
differences. Then \(Y-A=A-Y\) holds precisely for the pairs
\[
   A=\{0,u,4u\},\qquad Y=\{0,2u,8u\},\qquad
   \operatorname{ord}(u)=15 .
\]

**Proof.** Write \(A=\{0,a,b\}\), \(Y=\{0,c,d\}\). The disjointness
condition forbids any nonzero point of either set from being equal or
opposite to a point of the other. Also \(a+b\ne0\), since the Sidon
condition distinguishes the sum of \(a,b\) from \(0+0\). Likewise
\(c+d\ne0\).

By symmetry, \(a\in A-Y=Y-A\), so some element of \(Y\) equals
\(a,\ 2a\), or \(a+b\). The first is forbidden. Applying the same
argument to \(b\) shows that if \(a+b\notin Y\), then \(Y=2A\), the
pointwise double of \(A\), since doubling is injective. Interchanging
the sets gives \(A=2Y\) if \(c+d\notin A\).

If both sums lie in the opposite set, relabel to obtain \(c=a+b\) and
\(a=c+d\). Then \(d=-b\), which is forbidden. If just one does, we
may take \(c=a+b\) and \(c+d\notin A\). Now
\(\{a,b\}=\{2c,2d\}\), so \(c=2c+2d\). The element \(2d=-c\) in
\(A\) is again forbidden.

It follows that \(Y=2A\) and \(4A=A\). Multiplication by four cannot
fix a nonzero point \(a\) of \(A\), since that would put \(2a=-a\) in
\(Y\). It must exchange \(a,b\). Thus \(b=4a\) and \(15a=0\).
Order dividing three would give \(a=b\), and order dividing five
would give \(b=-a\), violating the Sidon condition. Hence \(a\) has
order 15. Conversely, in units of \(u\) the two internal difference
lists are \(\{\pm1,\pm3,\pm4\}\) and \(\{\pm2,\pm6,\pm7\}\) modulo
15, and \(Y-A=\{0,\pm1,\pm2,\pm4,\pm7\}\) is symmetric. \(\square\)

At \(p=3\), a group of order 27 has no element of order 15, so the
three-point lemma precludes (T). This finishes the proof on paper.

## How many exact zeros can an ordinary system have?

**Corollary.** In \(C_3\times\mathbb F_p^2\), \(p\ge5\), condition (i)
alone gives at most \((p-1)^2/2\) zeros of \(\widehat S\) for each
\(S\in\{A,X,Y\}\). This is less than one sixth of the \(3p^2-1\)
nontrivial characters. Equality in the count is attained under (i)
at \(p=5\).

**Proof.** All possible zeros are characters of the plane, by the
preceding layer argument. For a nonzero linear form \(\ell\) on the
plane, \(\sum_{s\in S}\zeta_p^{\ell(\pi s)}=0\) precisely when the
\(p\) values \(\ell(\pi s)\) are distinct, where \(\pi\) forgets the
\(C_3\) coordinate. Indeed, a polynomial of degree at most \(p-1\),
with coefficient sum \(p\), is divisible by \(\Phi_p\) only when it
equals \(\Phi_p\). Repeated points in the projection therefore give
no zeros. Otherwise \(\pi S\) is a \(p\)-set, and each direction
containing no difference of distinct projected points contributes
\(p-1\) zeros, one for each form with that kernel. The projected set
cannot lie on an affine line, since then the \(p(p-1)\) distinct
internal differences would all lie in a subgroup of order \(3p\).

We include the prime-field direction bound. If there is a missing
direction, use it as the vertical axis. The points are then the
graph of a polynomial \(F\) over \(\mathbb F_p\), by interpolation,
of degree \(2\le d\le p-1\) since the graph is noncollinear. Write
\(p-1=jd+i\), \(0\le i<d\), and put \(s=i+j\). Then
\(1\le s\le(p-1)/2\). To see \(i\le j(d-2)\), use \(i=0\) for \(d=2\),
use \(i\le d-2\) by parity for \(j=1\), and use
\(i\le d-1\le2(d-2)\) in the remaining case.

Consider \(P(m)=\sum_{x\in\mathbb F_p}(F(x)-mx)^s\).
Its coefficient at \(m^i\) is
\((-1)^i\binom si\sum_x x^iF(x)^j\ne0\). The polynomial in this
last sum has degree exactly \(p-1\), so the sum equals minus its
leading coefficient, by the power sums in \(\mathbb F_p\).
The coefficient at \(m^s\) vanishes as \(\sum_x x^s=0\).
Each missing finite slope \(m\) makes \(F(x)-mx\) a permutation, so
\(P(m)=0\). There are at most \(s-1\) such slopes and one vertical
direction. This gives at most \((p-1)/2\) missing directions.
The checker supplies a triple at \(p=5\) with eight zeros for
\(A\) and directly checks all 60 internal differences. \(\square\)

This bound distinguishes exact zeros from small nonzero coefficients
in the admissible model. Along any sequence of admissible triples of
prime sizes \(p\to\infty\) in these groups, the accepted small-spectrum
inequality gives a lower limit of \((\sqrt5-1)/6\) for the fraction
with \(|\widehat A|\le p^{1/4}\). In its notation take
\(t=p^{-1/2}\), since \(V=O(1/p)\) at order \(3p^2\). Subtracting the
zero bound leaves a lower limit of at least \((\sqrt5-2)/6\) for the
fraction with \(0<|\widehat A|\le p^{1/4}\). At every prime
\(p\ge10^8\), the finite estimate in the same source gives more than
\(1/30\) of the nontrivial characters with
\(0<|\widehat A|^2\le p/1000\). Both conclusions are conditional on
the indicated triples existing. [Small-spectrum theorem and finite estimate](SMALL_SPECTRUM.md#finite-estimates)

## Exact checks and scope

The checker computes primitive-root sums using integer polynomial
remainders modulo \(\Phi_{3q}\). It enumerates *all* multisets of
\(p\) phases in \(C_3\times C_q\), including multiplicities. Split
each sorted multiset after its first \(\lfloor p/2\rfloor\) terms.
The program joins two halves with opposite remainders and enforces
the order at the split. Every zero has exactly one such split. It
compares the complete list with the single-layer cycles in the lemma.

| \(p\) | \(q\) | Multisets represented | Zeros |
|---:|---:|---:|---:|
| 2 | 2 | 21 | 3 |
| 2 | 4 | 78 | 6 |
| 5 | 5 | 11,628 | 3 |
| 5 | 25 | 22,537,515 | 15 |
| 7 | 7 | 888,030 | 3 |

A separate enumeration takes every \(k\)-set containing zero and
tests Sidonicity by unordered sums including doubles. Two such sets
have disjoint nonzero internal differences exactly when their \(k^2\)
cross sums are distinct. It then tests \(Y-A=A-Y\) as an equality of
sets, before any choice of \(X\). These are counts of centered,
ordered pairs \(A,Y\). The last two rows check the positive direction
of the three-point lemma, including all generating elements.

| \(G\) | \(k\) | Centered Sidon sets | Pairs with disjoint differences | Symmetric \(Y-A\) |
|:---|---:|---:|---:|---:|
| \(C_{12}\) | 2 | 10 | 80 | 0 |
| \(C_2\times C_6\) | 2 | 8 | 48 | 0 |
| \(C_{27}\) | 3 | 288 | 33,696 | 0 |
| \(C_3\times C_9\) | 3 | 294 | 34,992 | 0 |
| \(C_3^3\) | 3 | 312 | 39,312 | 0 |
| \(C_{15}\) | 3 | 72 | 504 | 4 |
| \(C_3\times C_{15}\) | 3 | 888 | 491,904 | 16 |

Two controls in \(C_3\times\mathbb F_p^2\) test the hypotheses.
The Sidon parabola \(A=\{(1,t,t^2):t\in\mathbb F_p\}\) has a mixed
zero for the character \((r,x,y)\mapsto\omega^r\zeta_p^x\).
Also, the three sets \(\{(0,t,0)\},\{(1,0,t)\},\{(0,0,t)\}\), each
indexed by \(t\in\mathbb F_p\), give (T) when internal differences
may repeat. Both controls are checked at \(p=5,7,11\).

For the zero bound, the checker exhausts all \(5^5-25=3{,}100\)
nonaffine graphs over \(\mathbb F_5\). Of these graphs, 2,600 have one
missing direction and 500 have two. The explicit triple in the
checker realizes two for \(A\), with its eight character zeros
verified by cyclotomic division over all 75 characters.

Run in this directory with Python 3.10 or later. The only dependencies
are the standard library and the accepted cyclotomic routines in this
directory. [Checker](prime_tilings.py) · [Deterministic output](prime_tilings.log) · [Cyclotomic routines](exact_cyclic.py)

~~~sh
python3 -ISB prime_tilings.py > /tmp/prime-tilings-replay.log
diff -u prime_tilings.log /tmp/prime-tilings-replay.log
~~~

Ordinary admissibility permits repeated entries in the three shift
lists. At order 75 a separate exhaustive computation excludes even
admissible five-point systems in both groups. For larger primes the
theorem leaves open the existence of admissible triples with missing
shifts. The integer three-type constant and the parent 34-partition
problem also remain open. [Order-75 classification](ORDER_75.md) · [Allowed overlaps](NEAR_TILING.md#the-two-kinds-of-overlap)

For the surrounding Sidon subset problem, the supplied offline works
include the upper bound of Phal and Gemini and the compression lower
bound of Bailleul and Riblet. The earliest proof of the lower
coefficient \(2/(3\sqrt3)\) in that collection is the October 2026
sidon-palomar report, followed by Park's proof. Literature coverage
here is limited to that collection. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) · [Park](https://doi.org/10.5281/zenodo.24528338)
