# Balanced exact shift-2 tilings in cyclic groups

**Theorem.** For every integer \(k\ge2\), the cyclic group
\(G=\mathbb Z/(3k^2)\mathbb Z\) has no balanced three-type system
satisfying (i) and the exact tiling (T). At \(k=1\), the sets
\(A=Y=\{0\}\), \(X=\{1\}\) in \(\mathbb Z/3\mathbb Z\) attain (T).

Here \(A,X,Y\subseteq G\) each have \(k\) elements. Condition (i) means
that all ordered differences of unequal points taken *within* \(A\),
within \(X\), and within \(Y\) are distinct in the combined list.
Condition (T) means that every element of \(G\) occurs exactly once
among the three lists \(x-a,\ a-x,\ y-a\), with \(a\in A,\ x\in X,\ y\in Y\)
in the corresponding pairs. In particular, \(X\cap Y=\varnothing\),
since \(x=y\) would repeat \(x-a=y-a\) for any \(a\in A\). These are
the conditions of the three-type calibration \((04)|2|6\) for Erdős
#530. The previous cyclic criterion left 2,526 sizes, including \(k=4\)
in \(\mathbb Z/48\mathbb Z\). The proof below includes every size and
uses no computation. [Definitions and earlier criterion (6)](NOTES.md#3a-exact-tilings-do-not-exist-for-large-k-cyclic-model)

## A nonzero Fourier coefficient of a Sidon set

Let \(A\) have \(k\) elements in a finite abelian group \(G\), with
at most one ordered representation of each nonzero difference. Let
\(\chi\) be a character of order \(n>1\), let \(D=|G|/n\), and let
\(\omega(n)\) denote the number of distinct prime divisors of \(n\).
Write \(\widehat A(\chi)=\sum_{a\in A}\chi(a)\).

**Lemma 1.** If \(k>D\,2^{\omega(n)-1}\), then \(\widehat A(\chi)\ne0\).

**Proof.** Choose a primitive \(n\)-th root \(\zeta\) and write
\(\chi(g)=\zeta^{t(g)}\). The map \(t:G\to\mathbb Z/n\mathbb Z\) is
surjective and each fibre has size \(D\). For the Ramanujan sum
\(c_n(t)=\sum_{u\bmod n,\ (u,n)=1}\zeta^{ut}\), put \(m=n/\gcd(n,t)\).
The reduction of units modulo \(n\) onto units modulo \(m\) has
fibres of size \(\varphi(n)/\varphi(m)\). Surjectivity follows by
lifting at each prime power dividing \(n\) and using the Chinese
remainder theorem. The sum of the primitive \(m\)-th roots is
\(\mu(m)\), by Möbius inversion of the sum of all \(m\)-th roots.
Therefore
\[
 c_n(t)=\mu(m)\frac{\varphi(n)}{\varphi(m)},\qquad
 \sum_{t\bmod n}\max\{0,-c_n(t)\}=\varphi(n)2^{\omega(n)-1}.
 \tag{1}
\]
Indeed \(\varphi(m)\) residues give each \(m\mid n\), and exactly
\(2^{\omega(n)-1}\) squarefree divisors have an odd number of prime
factors.

Expand the sum of \(|\widehat A(\chi^u)|^2\) over the units \(u\bmod n\).
The diagonal contributes \(k\varphi(n)\). Each off-diagonal pair
contributes \(c_n(t(a-b))\). For a given negative value at a residue
\(t\), at most \(D\) ordered pairs can occur there, since their
nonzero differences in \(G\) are distinct. Hence
\[
 \sum_{(u,n)=1}|\widehat A(\chi^u)|^2
 \ \ge\ \varphi(n)\bigl(k-D\,2^{\omega(n)-1}\bigr).
 \tag{2}
\]
Under the strict inequality in the lemma this sum is positive. The
coefficients \(\widehat A(\chi^u)\) are Galois conjugates of
\(\widehat A(\chi)\), so the vanishing of one would force all to vanish.
This proves the claim. At the boundary, \(A=\{0,1\}\) in
\(\mathbb Z/4\mathbb Z\) has a zero at the order-two character, where
\(k=D=2\). [Earlier conjugacy argument in Lemma Z](NOTES.md#3a-exact-tilings-do-not-exist-for-large-k-cyclic-model)

## The value at zero and the shift operators

Negation exchanges \(X-A\) and \(A-X\). Under (T) their complement
\(Y-A\) is therefore symmetric. A zero in either of the exchanged
sets would occur twice, so zero has its unique representation in
\(Y-A\). Thus \(A\) and \(Y\) share exactly one point.

Write \(W=X\cup Y\) and let \(r_{S-T}(g)\) count the ordered
representations \(g=s-t\). Set
\[
 f(g)=r_{W-W}(g)-r_{X-X}(g)
     =r_{Y-Y}(g)+r_{X-Y}(g)+r_{Y-X}(g).
\]
Then
\[
 f(0)=k,\qquad 0\le f(g)\le3\quad(g\ne0).                     \tag{3}
\]
The first identity uses \(X\cap Y=\varnothing\). A repeated
representation \(x-y=x'-y'\) with distinct pairs would give
\(x-x'=y-y'\ne0\), contradicting (i). Thus each cross term is at
most one, and the Sidon property of \(Y\) bounds its internal term.

At every nontrivial character with \(\widehat A(\chi)\ne0\),
\(\widehat f(\chi)=0\). Indeed (T) gives
\(\widehat W\,\overline{\widehat A}+\widehat A\,\overline{\widehat X}=0\)
there. Taking absolute values gives \(|\widehat W|=|\widehat X|\),
and \(\widehat f=|\widehat W|^2-|\widehat X|^2\). This is the exact
tiling identity of the accepted three-type analysis.
[Proposition 2](NOTES.md#3-what-saturation-forces-in-the-cyclic-model)

**Lemma 2.** Write \(N=|G|\) and assume \(G=\mathbb Z/N\mathbb Z\).
Choose a nonempty set \(P\) of primes dividing \(N\). Suppose that
\(\widehat A(\chi)\ne0\) whenever \(\chi\) is nontrivial on the
order-\(p\) subgroup for every \(p\in P\). Then (i) and (T) imply
\[
                         k\le3\cdot2^{|P|-1}.                  \tag{4}
\]

**Proof.** Put \(t_p=N/p\bmod N\) and \(\tau_t f(g)=f(g+t)\).
The finite difference \(\prod_{p\in P}(1-\tau_{t_p})f\) vanishes
identically. To see this, expand \(f\) in characters. A character
trivial on any one of the subgroups is killed by that difference.
Every other character has zero coefficient in \(f\) by the hypothesis
and the tiling identity. Evaluate the product at zero. Every nonempty
subset sum of the \(t_p\) is nonzero. For any \(p\) in that subset,
all its other summands vanish modulo the full power of \(p\) dividing
\(N\), while \(N/p\) does not. Move the terms indexed by odd subsets
to the other side. Their sum is at most \(3\cdot2^{|P|-1}\) by (3),
whereas the even subsets contribute at least \(f(0)=k\). ∎

## Proof of the theorem

First assume \(k>3\cdot2^{\omega(k)-1}\) and choose \(P\) to be the
primes dividing \(k\). A character of order \(n\mid N\) is trivial
on the subgroup generated by \(N/p\) exactly when \(n\mid N/p\).
To survive every difference it must therefore have the full
\(p\)-power of \(N=3k^2\) in its order at each \(p\mid k\).

| Case | Possible surviving order \(n\) | \(D\,2^{\omega(n)-1}\) in Lemma 1 |
|---|---:|---:|
| \(3\mid k\) | \(3k^2\) | \(2^{\omega(k)-1}\) |
| \(3\nmid k\) | \(k^2\) | \(3\cdot2^{\omega(k)-1}\) |
| \(3\nmid k\) | \(3k^2\) | \(2^{\omega(k)}\) |

In every row Lemma 1 gives the nonvanishing required by Lemma 2.
Inequality (4) contradicts the assumption on \(k\). This covers
every \(k\ge4\) except \(6\). For one prime factor the threshold
is three. For two distinct prime factors the smallest product is
six, and all other integers with two distinct prime factors exceed
six. For \(s=\omega(k)\ge3\) we have
\(k\ge 2\cdot3\cdot5\cdot2^{s-3}>3\cdot2^{s-1}\).
In particular \(k=4\) has surviving orders \(16,48\) and thresholds
three and two.

For **\(k=6\)** choose only the subgroup of order three in
\(\mathbb Z/108\mathbb Z\). The surviving character orders are
\(27,54,108\), with thresholds \(4,4,2\) in Lemma 1. Lemma 2
would give \(6\le3\).

For **\(k=3\)** the group has order 27. Lemma 1 rules out a
Fourier zero at order 27. A zero at order nine would make
\(\sum_{a\in A}z^{a\bmod9}\) divisible by \(\Phi_9(z)=1+z^3+z^6\).
The quotient has degree at most two. Its coefficients equal the
first three coefficients of the dividend and are nonnegative integers.
Since the dividend has total coefficient sum three, the quotient is
a monomial. Thus \(A\bmod9\) consists of \(u,u+3,u+6\), once each.
Write its points as \(u+3b_i\) with \(b_i\in\mathbb Z/9\mathbb Z\)
and \(b_i\equiv i\bmod3\). The three differences
\(b_1-b_0,b_2-b_1,b_0-b_2\) telescope to zero. They must be distinct
by (i), so they are \(1,4,7\) in some order. Their sum is three
modulo nine, a contradiction. Hence the spectrum of \(f\) is
supported on characters of order dividing three, so \(f(g+3)=f(g)\).
At each of the eight nonzero multiples of three in \(G\), (3) now
gives \(f(g)=3\). This requires \(r_{Y-Y}(g)=1\) at all eight, but
\(Y\) has only six ordered pairs of distinct elements.

For **\(k=2\)**, translate the unique common point of \(A,Y\) to
zero and write \(A=\{0,a\},Y=\{0,y\}\). The symmetric
set \(Y-A=\{0,-a,y,y-a\}\) has four distinct elements. Neither
\(-a\) nor \(y\) is self-inverse, since (i) distinguishes the two
orientations of each internal pair. Negation must fix at least one
of the three nonzero elements, so it fixes \(y-a\) and exchanges
\(-a\) with \(y\). This gives \(y=a\), contradicting uniqueness at
zero. The case \(k=1\) follows by listing the three differences in
the example above. ∎

## Exact checks and scope

The checker computes Ramanujan sums by the divisor formula, checks
their negative mass for every \(2\le n\le128\), and tests (2) on
every Sidon subset containing zero in cyclic groups through order 24.
For an independent test of vanishing it divides the integer
coefficient polynomial by the cyclotomic polynomial. Among all 288
three-point Sidon sets containing zero in \(\mathbb Z/27\mathbb Z\),
54 vanish at order three and none at orders nine or 27. The script
checks the shift operators by polynomial multiplication and division for
all nonempty choices of prime subgroups in cyclic groups through
order 60 and reads every size in the earlier criterion's exception
list. [Exact checker](exact_cyclic.py) · [Earlier exception list](undecided_k.txt)

A separate enumeration in the same script uses only a necessary
condition of (T). Translate the unique common point of \(A,Y\) to
zero as above. Enumerate all Sidon \(A,Y\) of the given size
containing zero, discard overlapping internal difference sets, and
test \(Y-A=A-Y\) with integer bit sets. Multiplication by a unit
permutes all candidate \(Y\), so each representative for \(A\) has
its number of partners multiplied by its orbit size. Among the
80, 33,696 and 10,214,400 ordered pairs with disjoint internal
differences at \(k=2,3,4\), respectively, none passes the symmetry
test. This exhausts the necessary pairs before choosing \(X\).
For a check on the exact tiling condition itself, in \(\mathbb Z/12\mathbb Z\)
the sets \(A=\{0,3\}, X=\{1,8\}, Y=\{0,6\}\) give all 12 residues
exactly once. The two orientations of the internal \(Y\)-difference
both give six, violating (i). At \(k=4\), an independent enumeration
under all four admissibility conditions gives a maximum of 41 of the
48 residues. [Coverage enumeration](NEAR_TILING.md)

Run from the repository root.

~~~sh
python3 -ISB experiments/erdos530/upper-block-34/three-type/exact_cyclic.py
scripts/check.sh
~~~

The exclusion is a paper theorem for exact tilings. It forces at least
one missing residue for every \(k\ge2\). For a system satisfying all
four admissibility conditions, the earlier coincidence count gives at
most \(3k\) missing residues. Whether such systems exist for unbounded
\(k\) remains open, as do the integer three-type constant and the 34
block partitions. [Coincidence count, equation (1)](NEAR_TILING.md#the-two-kinds-of-overlap)

The Fourier identity used here comes from the swarm's earlier
three-type note. For the surrounding Erdős problem, the offline
collection includes the Phal–Gemini upper bound, the Bailleul–Riblet
compression argument, and the universal lower coefficient
\(2/(3\sqrt3)\) in the October sidon-palomar report and in Park's
later proof. The October report is the earliest such proof in this
collection. Literature checking was limited to these offline sources.
[Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Bailleul–Riblet](https://arxiv.org/abs/2605.03181) ·
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) ·
[Park](https://doi.org/10.5281/zenodo.24528338)
