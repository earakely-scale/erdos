# Small Fourier coefficients in a nearly saturated three-type system

Suppose a sequence of admissible three-type systems has \(k\) points of
each type in a finite abelian group of order \(N\), with
\(k\to\infty\) and \(N/k^2\to3\). A proportion of at least
\((\sqrt5-1)/6=0.206011\ldots\) of its nontrivial characters must have
\(|\widehat{1_A}|=o(\sqrt k)\), in the precise threshold sense of
Theorem 1 below. The full interval allowed by the degree-four moment
conditions for the mass at zero in a limiting distribution is
\[
                 \left[\frac{\sqrt5-1}{6},\frac25\right].
\]
At the critical order \(N=3k^2\), even the fixed cutoff
\(|\widehat{1_A}|\le12\) contains at least one tenth of the characters
in the liminf. Both endpoints of the moment interval have explicit
finite probability measures. Existence of
a sequence of admissible systems, and the constant for the integer
column problem, remain open. These are paper results for the finite-group
calibration of the partition \((04)|2|6\) in Erdős #530.
[Three-type conditions and the integer model](NOTES.md#2-exact-conditions)

## Finite estimates

Let \(G\) be a finite abelian group of order \(N>1\). Let
\(A,X,Y\subseteq G\) have the same size \(k\ge1\). Write
\(D_P=\{p-p':p,p'\in P,\ p\ne p'\}\). We use all four admissibility
conditions of the three-type note.

1. Every nonzero ordered internal difference occurs at most once in
   the combined list for \(A,X,Y\).
2. \((X-Y)\cap D_A=\varnothing\).
3. An equality \(x+x'=a+a'\) with \(x,x'\in X\), \(a,a'\in A\)
   forces \(a=a'\).
4. \((X+Y)\cap(A+A)=\varnothing\).

Choose a nontrivial character uniformly, write
\(\widehat{1_P}(\chi)=\sum_{p\in P}\chi(p)\), and set
\[
 (\alpha,\xi,\upsilon)=
 (\widehat{1_A},\widehat{1_X},\widehat{1_Y})/\sqrt k,\quad
 S=|\alpha|^2+|\xi|^2+|\upsilon|^2,\quad
 R=(\xi+\upsilon)\bar\alpha+\alpha\bar\xi,\quad
 F=|\xi+\upsilon|^2-|\xi|^2 .
\]
In particular \(\xi+\upsilon\) counts a common point of \(X,Y\) twice.
Put \(s=|X\cap Y|\) and let \(m\) be the number of residues of
multiplicity two in the three lists \(x-a,a-x,y-a\). We use
\(h=N-1-3k(k-1)\), \(\Delta=N-3k^2\), and
\[
 \begin{aligned}
 U&=\frac{(h+1)(N-h-1)}{k^2(N-1)},&
 V&=\frac{N(\Delta+2m)-\Delta^2}{k^2(N-1)},\\
 M&=\frac{N-k}{N-1},&
 J&=\frac{N(2-1/k)-k^2}{N-1},&
 L&=\frac{N(k+2s)-3k^2}{k(N-1)} .
 \end{aligned}                                                     \tag{1}
\]

**Theorem 1.** Write \(\phi=(1+\sqrt5)/2\). For every \(t>0\), the
fraction \(p_t=\Pr(|\alpha|^2\le t)\) satisfies
\[
 L\ \le\ \phi(3p_t+\sqrt{Up_t})+\sqrt{10MV/t},
 \qquad
 p_t\ \le\ 1-\frac{(M-t)_+^2}{J}.                               \tag{2}
\]
The unrestricted second moment on the complementary frequencies satisfies
\[
 \mathbb E\big[F^2\,1_{|\alpha|^2>t}\big]\ \le\ 30V/t+4\phi^2U. \tag{3}
\]
Along every sequence above, take any \(t_k>0\) with \(t_k\to0\) and
\(V/t_k\to0\), for example \(t_k=\sqrt V+1/k\). Then
\[
 \frac{\sqrt5-1}{6}\le\liminf p_{t_k}\le\limsup p_{t_k}\le\frac25 .
                                                                    \tag{4}
\]

**Proof.** The holes \(H=G\setminus(\{0\}\cup D_A\cup D_X\cup D_Y)\)
have size \(h\). By condition 1 the sum of the three internal
difference multiplicities is
\((3k-1)1_{\{0\}}+1_G-1_H\). At every nontrivial character this
gives \(k(S-3)=-(1+\widehat{1_H})\). Parseval applied to
\(1_{\{0\}}+1_H\), whose support has size \(h+1\), gives
\(\mathbb E(S-3)^2=U\) after removing the trivial character.
This uses the shift-zero identity from the earlier exact tiling
criterion. [Theorem E, proof](NOTES.md#3a-exact-tilings-do-not-exist-for-large-k-cyclic-model)

Write \(r(g)\) for the total multiplicity of \(g\) in the three
shift-two lists. Each list is injective by condition 1, and condition 4
separates \(A-X\) from \(Y-A\). Hence \(r\le2\). The overlap count gives
\[
 m=ks+\sum_{a\in A}\#\{(x,x')\in X^2:x+x'=2a\}\le3k .
\]
Indeed, condition 2 forces \(x-a=y-a'\) to come from \(x=y,a=a'\).
Condition 3 forces \(x-a=a'-x'\) to have \(a=a'\). Two shared
points of \(X,Y\) would repeat a nonzero internal difference, so
\(s\le1\). For each \(a\) the Sidon property allows at most two
ordered \(X\)-pairs. These counts include doubles and elements of order
two. There are \(\Delta+m\) residues of multiplicity zero, so
\(\sum_g(r(g)-1)^2=\Delta+2m\). The nontrivial Fourier coefficients
of \(r-1\) are \(kR\), and its trivial coefficient is \(-\Delta\).
Thus \(\mathbb E|R|^2=V\). This also applies when \(\Delta<0\).
[Coverage identity](NEAR_TILING.md#the-two-kinds-of-overlap)

Orthogonality gives \(\mathbb E|\alpha|^2=M\) and
\(\mathbb E|\alpha|^4=J\), since the internal additive energy of a
Sidon \(k\)-set is \(2k^2-k\). The same holds for \(\xi,\upsilon\).
Also \(\mathbb E F=L\), by expanding
\(F=|\upsilon|^2+2\operatorname{Re}(\xi\bar\upsilon)\) and using
\(\sum_\chi\widehat{1_X}\overline{\widehat{1_Y}}=Ns\). All these
expectations subtract the value at the trivial character.

The Hermitian form \(F\) in \((\xi,\upsilon)\) has matrix
\(\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)\), with
eigenvalues \(\phi,-1/\phi\). Thus \(|F|\le\phi S\). Equivalently, with \(T=|\xi|^2+|\upsilon|^2\),
one can verify the eigenvalue bounds from the identity
\(T^2+TF-F^2=|\xi^2+\xi\upsilon-\upsilon^2|^2\ge0\).
When \(\alpha\ne0\), compare the absolute values of
\((\xi+\upsilon)\bar\alpha\) and \(-\alpha\bar\xi\). The reverse
triangle inequality gives
\[
 |F|\le\frac{|R|}{|\alpha|}(|\xi+\upsilon|+|\xi|)
      \le\frac{|R|}{|\alpha|}\sqrt{5(|\xi|^2+|\upsilon|^2)} .      \tag{5}
\]
On \(B=\{|\alpha|^2\le t\}\) we have
\(\mathbb E[F1_B]\le\phi(3p_t+\sqrt{Up_t})\) by Cauchy–Schwarz.
On its complement (5) gives
\(\mathbb E[|F|1_{B^c}]\le\sqrt{10MV/t}\).
This proves the first inequality of (2). For the second, split the
mean of \(|\alpha|^2\) over the same two sets to get
\(M\le t+\sqrt{J(1-p_t)}\). Here \(J>0\) since conditions 1–4
imply \(k<N\) and hence \(M>0\).

To get (3), use (5) on \(B^c\cap\{S\le6\}\), where
\(F^2\le30|R|^2/t\). On \(\{S>6\}\) use
\(F^2\le\phi^2 S^2\le4\phi^2(S-3)^2\). Both estimates include
arbitrarily large values of \(|F|\). Finally \(h=o(k^2)\),
\(\Delta=o(k^2)\), \(m\le3k\) and \(s\le1\) along the stated
sequence. Formula (1) gives \(U,V\to0\), \(M,L\to1\) and
\(J\to5/3\). Apply (2) and use \(1/(3\phi)=(\sqrt5-1)/6\). ∎

For cyclic groups the earlier Sidon zero count is
\(O(\tau(N)2^{\omega(N)}N/k)=o(N)\) here. Indeed
\(2^{\omega(N)}\le\tau(N)=N^{o(1)}\). Consequently (4) also
applies to the proportion with \(0<|\alpha|^2\le t_k\) in cyclic
groups. The very small coefficients in this conclusion can be nonzero.
[Lemma Z](NOTES.md#3a-exact-tilings-do-not-exist-for-large-k-cyclic-model)

**A finite consequence.** At \(N=3k^2\), \(k\ge10^8\), every
admissible balanced triple would satisfy
\(1/5<p_{1/1000}<201/500\). In this range
\(U\le3/k\), \(V\le(601/100)/k\), \(1-1/k\le M,L\),
\(M\le1\), and \(J\le5/3\), by (1).
Use \(\phi<81/50\), \(\sqrt U<1/5000\), and
\(\sqrt{10MV/t}<1/40\) in (2). If \(p_t\le1/5\) the first
right side is at most \((81/50)(3/5+1/5000)+1/40<1-10^{-8}\).
For the upper bound use \(M-t>9989/10000\) and
\((3/5)(9989/10000)^2>299/500\).

**Bounded coefficients at the critical group order.** If \(N=3k^2\),
there is a restriction even at a fixed, unnormalized cutoff. For every
\(B>0\), along any such admissible sequence,
\[
 \liminf_{k\to\infty}\Pr(|\widehat{1_A}|\le B)
 \ \ge\ \frac{\big(1-(1+\sqrt2)\sqrt6/B\big)_+}{3\phi}.          \tag{5a}
\]
In particular at least one tenth of the coefficients have absolute
value at most 12 in the liminf. For every \(B_k\to\infty\) with
\(B_k=o(\sqrt k)\), the liminf at \(B_k\) is at least \(1/(3\phi)\)
and the limsup is at most \(2/5\). In cyclic groups one may exclude
the exact zeros in all these statements.

To see this, keep the sum of norms in the first inequality of (5).
Cauchy–Schwarz on \(\{|\alpha|^2>t\}\) and the triangle inequality
in \(L^2\) give the sharper error
\[
    \big(\sqrt{M+L}+\sqrt M\big)\sqrt{V/t}
\]
in place of \(\sqrt{10MV/t}\) in (2). Indeed
\(\mathbb E|\xi+\upsilon|^2=M+L\). Now \(kV\le6N/(N-1)\)
at the critical order. Taking \(t=B^2/k\) proves (5a).
The right side is greater than \(1/10\) at \(B=12\), since
\((1+\sqrt2)\sqrt6=\sqrt6+\sqrt{12}<6\) and \(\phi<5/3\).
Taking \(t=B_k^2/k\) in (2) proves the moving-cutoff assertion.

The fixed bound at 12 already holds for every \(k\ge2500\) at the
critical order. Indeed \(M+L\le 2+2/k\), \(M\le1\) and
\(\sqrt{kV}<49/20\). If \(p_{144/k}\le1/10\), then
\(\sqrt{Up_{144/k}}<11/1000\). With \(\phi<81/50\) and
\(1+\sqrt{2+2/k}<121/50\), the sharpened (2) would give
\[
  L < (81/50)(3/10+11/1000)+(121/50)(49/20)/12
    < 2499/2500\le 1-1/k\le L .
\]
In particular, if \(k\ge2500\) is prime and the group is cyclic,
more than a fraction \(1/10-1/k\) have \(0<|\widehat{1_A}|\le12\).
For these primes §3a gives at most \(3k-1\) exact nontrivial zeros,
and \((3k-1)/(3k^2-1)<1/k\).
[Prime-order count in Theorem E](NOTES.md#3a-exact-tilings-do-not-exist-for-large-k-cyclic-model)

## The limiting moment problem

**Theorem 2.** The joint laws of \((\alpha,\xi,\upsilon)\) along
such a sequence form a tight family. Every subsequential limit is
supported on
\[
 S=3,\qquad (\xi+\upsilon)\bar\alpha+\alpha\bar\xi=0,               \tag{6}
\]
and satisfies all 16 equalities and 12 inequalities of the accepted
degree-four moment problem. Its mass \(z\) on \(\{\alpha=0\}\)
lies in \([(\sqrt5-1)/6,2/5]\).
[Moment list and previous rational example](NOTES.md#4-the-degree-four-moment-problem)

**Proof.** The uniform bound on \(\mathbb ES\) gives tightness in
\(\mathbb C^3\). The two errors in (1) tend to zero, so the bounded
continuous functions \(\min(1,(S-3)^2)\) and \(\min(1,|R|^2)\)
have zero integral in every weak limit. This proves (6).
For every monomial of degree at most four, the absolute value is
bounded by \(1+S^2\). On \(S>6\), \(S^2\le4(S-3)^2\), so the
tail contributions tend to zero along the sequence. Continuous
bounded cutoffs therefore pass every such moment to the limit.

For a monomial of bidegree \((j,j)\), \(j=1,2\), let \(C\) count the
ordered equal-sum solutions with one set specified for each factor.
Orthogonality gives its finite mean
\[
                       \frac{NC-k^{2j}}{k^j(N-1)} .                \tag{7}
\]
At \(j=1\), \(C=k\) for matching sets and \(C\le1\) for different
sets. At \(j=2\), the three fourth powers have \(C=2k^2-k\), and
the three products of squared moduli for different sets have
\(C=k^2\) by their disjoint internal differences. This gives
\(5/3\) and \(2/3\) respectively. For
\(\alpha^2\bar\xi^2,\alpha^2\bar\xi\bar\upsilon,
|\alpha|^2\xi\bar\upsilon\) the counts are at most \(2k\), exactly
zero, and exactly \(ks\), respectively, by conditions 3, 4, and 2.
Their limiting means are all \(-1/3\). The other twelve quartic
counts are nonnegative, so their limiting means are real and at
least \(-1/3\). Together with total mass one this recovers the full list.

Under (6), \(F=0\) whenever \(\alpha\ne0\), because the two terms in
the second identity have equal absolute values. Hence
\(1=\mathbb EF\le3\phi z\). For the other endpoint, Cauchy–Schwarz
gives \(1=(\mathbb E|\alpha|^2)^2\le(1-z)\mathbb E|\alpha|^4
=(1-z)5/3\). Equality at the lower endpoint forces
\(\upsilon=\phi\xi\) on the zero set almost surely. Equality at the
upper endpoint forces \(|\alpha|^2=5/3\) on its complement almost
surely. ∎

**Corollary (arbitrary near-maximal sizes).** The conclusions about the
limiting law also hold for admissible sets of different sizes whose
total \(n=|A|+|X|+|Y|\) satisfies \(n/\sqrt N\to\sqrt3\) as
\(N\to\infty\). Normalize all three coefficients by \(\sqrt k\),
where \(k=\min(|A|,|X|,|Y|)\). There are positive thresholds \(t\to0\) that yield (4) for the original
first set.

Indeed, condition 1 gives \(\sum_P |P|(|P|-1)\le N-1\), so
\[
 \sum_{P=A,X,Y}(|P|-n/3)^2\le N-1+n-n^2/3=o(N).
\]
Thus \(k\sim\sqrt{N/3}\) and deleting at most \(b=o(k)\) points
from each set makes all three sizes \(k\). All four conditions pass
to subsets. Each deleted set \(D\) is Sidon, so orthogonality gives
\[
 \mathbb E|\widehat{1_D}/\sqrt k|^4
 \le\frac{2N b^2}{(N-1)k^2}=o(1).
\]
The difference between each pair of normalized coefficients tends to
zero in fourth mean. The original and trimmed triples therefore have
the same subsequential laws and limiting moments through degree four,
by Hölder's inequality and the bounded fourth moments of the trimmed
coordinates. For the shrinking threshold, use
\(t=\sqrt{V'+b/k}+1/k\), where \(V'\) is (1) for the trimmed triple.
The event that the normalized first coefficient changes by more than
\(\sqrt t/2\) has probability \(o(1)\) by the fourth-moment estimate.
Thus its original small-coefficient probability lies between the
trimmed probabilities at \(t/4\) and \(9t/4\), up to \(o(1)\).
Both cutoffs satisfy Theorem 1. Scaling by \(\sqrt{|A|}\) instead
changes these cutoffs by a factor tending to one.

## Both endpoints are attained in the moment problem

The degree-four relaxation consists of probability measures satisfying (6) and the
listed moments. To describe their atoms, an orbit \(P(u,v)\), for
real \(u,v\ge0\) with \(5u+v<3\), assigns equal probabilities
to the four sign choices
\[
 \alpha=\sqrt{3-5u-v},\qquad
 \xi=\epsilon(\sqrt u+i\sigma\sqrt v),\qquad
 \upsilon=-2\epsilon\sqrt u,\qquad \epsilon,\sigma\in\{-1,1\}.
\]
Repeated points receive their total weight. A point \(Z(B,C,D)\) has
\(\alpha=0\) and real \(\xi,\upsilon\) with \(\xi^2=B\),
\(\upsilon^2=C\), \(\xi\upsilon=D\), taking \(\xi\ge0\). In each use
\(B+C=3\) and \(D^2=BC\). Both types satisfy (6).

Put \(d=\sqrt5\). For the **lower endpoint**, use a single zero point
\[
 Z\left(\tfrac32-\tfrac{3d}{10},\tfrac32+\tfrac{3d}{10},
         \tfrac{3d}{5}\right)
 \quad\text{of weight }(d-1)/6,
\]
and the following weights on the indicated \(P(u,v)\).

| \(u\) | \(v\) | Weight |
|---:|---:|---:|
| 0 | \(3/2\) | \((65-29d)/30\) |
| 0 | 2 | \((-20+9d)/5\) |
| 0 | \(5/2\) | \((81-33d)/40\) |
| \(1/6\) | 0 | \((-9+9d)/40\) |
| \(1/6\) | 1 | \((75-27d)/80\) |
| \(1/2\) | 0 | \((21-5d)/80\) |

For the **upper endpoint**, take \(P(1/6,1/2)\) with weight \(3/5\).
For each choice \(B=(3\pm d)/2\) put \(C=3-B\), take
\(Z(B,C,1)\) with weight \(3/20\) and \(Z(B,C,-1)\) with
weight \(1/20\). The first coordinate vanishes with probability \(2/5\).

Here are details to verify both certificates. Write \(E_P\) for
integration against the weighted nonzero orbits, without
renormalization. On a \(P\)-orbit the squared moduli of the last
two coordinates are \(u+v\) and \(4u\), and
the orbit mean of \(\xi\bar\upsilon\) is \(-2u\).
For the lower endpoint the table gives, in order,
\[
 \begin{aligned}
 (E_P1,E_Pu,E_Pv) &=
 ((7-d)/6,(5-d)/20,(5-d)/4),\\
 (E_Pu^2,E_Puv,E_Pv^2)&=
 ((41-9d)/480,(25-9d)/160,(79-15d)/32).
 \end{aligned}
\]
For the upper endpoint these moments are \(3/5\) times their values
at \((1/6,1/2)\). Adding the zero points gives second moments
\(1,1,1\), pairwise cross means zero, fourth powers \(5/3\) and mixed
squared moduli \(2/3\). The sign symmetry kills all monomials with
an odd total power of \(\alpha,\bar\alpha\).
For the remaining monomials with two such factors, the real orbit
means of \(\xi^2,\xi\upsilon,\upsilon^2\) on \(P\) are
\(u-v,-2u,4u\). Multiplying by \(3-5u-v\) gives respectively \(-1/3,-1/3,2/3\)
after averaging. The same real mean \(-1/3\) occurs for both
\(\alpha^2\bar\xi\bar\upsilon\) and \(|\alpha|^2\xi\bar\upsilon\), and
\(\mathbb E\alpha^2\bar\upsilon^2=2/3\).
Of the free means with no \(\alpha\), the values for
\(\xi^2\bar\upsilon^2,|\xi|^2\xi\bar\upsilon,
|\upsilon|^2\upsilon\bar\xi\) are, respectively,
\[
  -7/12+9d/20,\quad 5/12-3d/20,\quad -1/12+3d/20
\]
at the lower endpoint and \(4/15,1/6,1/6\) at the upper.
All exceed \(-1/3\). The displayed weights are positive and sum to
one at each endpoint, using \(d^2=5\). Convex mixtures preserve every
moment constraint and (6), and interpolate the mass at zero. Together
with Theorem 2 this proves the asserted full interval. A uniform common rotation by fifth roots of unity also preserves the listed
moments and forces every unbalanced monomial of total degree at most four
to have mean zero. The checker evaluates every listed monomial separately in \(\mathbb Q(\sqrt5)\).
[Exact endpoint checker](spectrum_endpoints.py)

## Reproduction and scope

From this directory run the following commands.

~~~sh
python3 -ISB small_spectrum.py
python3 -ISB spectrum_endpoints.py
python3 -ISB verify_moment_point.py
~~~

The first checker evaluates the finite identities by independent
character sums and direct counting. It includes the accepted
four-point maximizer, examples with disjoint and overlapping
\(X,Y\), and groups on both sides of \(N=3k^2\). At the four-point maximizer modulo 48, the five mean identities give
\(U=27/47\), \(V=42/47\), and the four cutoffs \(1/50,1/3,1,5/2\)
select 0, 18, 29 and 45 of the 47 nontrivial characters respectively.
In the order-16 example, the internal differences of \(A\) and \(X\)
generate the two direct factors of \(\mathbb Z_4^2\). The product
of the four-point example with a two-element factor exercises the \(S>6\) term in (3).
The character sums and comparisons use integer cyclotomic polynomials
and rational isolation of the largest real conjugate of
\(2\cos(2\pi/n)\). The second checker verifies the zero mean squares of both pointwise
residuals on each support orbit, the 16 equalities and the 12 inequalities on both endpoint
measures and cross-checks its orbit formulas on the accepted
measure with zero mass \(13/63\). The repository command is
`scripts/check.sh`. [Finite checker](small_spectrum.py) ·
[Accepted moment verifier](verify_moment_point.py)

The remaining structural question is whether the Fourier coefficients
of three sets with disjoint Sidon difference sets can have such a
distribution along an actual sequence satisfying conditions 2–4.
The proof uses the complement of the internal differences in a finite
group. An integer window has a different boundary term. The 34 block
partitions remain open. The surrounding upper-bound construction is
described by Phal and Gemini. Bailleul and Riblet treat compression
for the lower bound. Among the offline sources, the October
sidon-palomar report is the earliest proof found of the coefficient
\(2/(3\sqrt3)\), followed by Park's proof. Literature checking was
limited to the offline collection.
[Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) ·
[Bailleul–Riblet](https://arxiv.org/abs/2605.03181) ·
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L73-L89) ·
[Park](https://doi.org/10.5281/zenodo.24528338)
