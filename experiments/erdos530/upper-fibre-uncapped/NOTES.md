# Projected Sidon sets in the eight-block host, for every progression width

**Theorem H** removes the width cap from the projected-progression exclusion at
\(c=3/4\), for relative deficit \(10^{-5}\) and at most \(\sqrt M/500\) edits.
For an integer Sidon set in \(I_L\), an affine map injective on \(I_L\), and
a period \(v\le2M\), the expected number of occupied residues in its image
is at most \((\sqrt{13822219/50000000}+o(1))\sqrt M\).
Density enters only in covering the possible label sets. Lemma 6′ and Theorem H
are paper proofs. The accompanying computation checks their constants and finite
examples. The inverse hypothesis of Theorem 3″ remains open, so this class
exclusion gives no new bound on \(\ell(N)\).
[The capped Theorem B](../upper-structured-stability/NOTES.md) ·
[Definition of (3∞) and Theorem 3″, §§1 and 5](../upper-structured-stability2/NOTES.md)

Write \(I_M=\{0,\ldots,M-1\}\), \(m=\sqrt M\), \(\beta=3/(4\sqrt2)\) and
\(k=\lceil\beta m\rceil\). A seed is an integer Sidon set of size \(k\)
in \(I_M\), with unordered pair sums unique including doubles. The random
host \(A_M\) deletes each \(x\in I_M\) independently with probability
\(q(x)=q_{\lfloor8x/M\rfloor}\), where
\[
 (q_0,\ldots,q_7)=(55,62,30,53,62,64,28,46)/100.
\]
For reduction \(\pi_v\) modulo \(v\), let \(F_a=I_M\cap\pi_v^{-1}(a)\)
and \(y(a)=1-\prod_{x\in F_a}q(x)\). This is the probability that \(A_M\)
hits \(F_a\), including zero for an empty fibre. For a set \(U\) of residues
write \(d_v(S,U)=|S|-|\pi_v(S)\cap U|\).

## Lemma 6′. A weighted count along any step

Let \(v,L\) be positive integers, \(B\subseteq I_L\) an integer Sidon set
of size \(s\), and \(\phi(j)=u+dj\bmod v\) injective on \(I_L\). Let
\(w:\mathbb Z/v\mathbb Z\to[0,1]\) be any weight, with jump set
\(P=\{a:w(a)\ne w(a-1)\}\) of size \(R\). For \(T\ge1\) and
\(0<\delta<1/2\) put
\[
 \Omega=\{\omega\in\mathbb Z:|\omega|\le T,\ \|d\omega/v\|\le\delta\},
 \qquad W=|\Omega|,
\]
where \(\|x\|\) is the distance to the nearest integer. Then
\[
 W\ge\frac{T}{\lceil1/\delta\rceil},\qquad
 \sum_{b\in B} w(\phi(b))\le
 \sqrt{1+s/W}\left(
    \sqrt{\sum_{a\bmod v} w(a)^2+2T}
   +\sqrt{R(4\delta v+1)+2T}\right).                         \tag{1}
\]
Taking \(w=y\) gives the claimed finite inequality for the host. It allows
nonunit steps and sets \(B\) whose image has repeated pair sums modulo \(v\).

**Proof.** Partition \([0,1)\) into \(h=\lceil1/\delta\rceil\) equal
half-open intervals. One contains the fractional parts of \(dj/v\) for at
least \((\lfloor T\rfloor+1)/h\) indices \(0\le j\le\lfloor T\rfloor\).
Subtract one fixed index in that cell from all its indices. The resulting
integers are distinct elements of \(\Omega\).

Let \(n_z\) count \((b,\omega)\in B\times\Omega\) with \(b+\omega=z\).
A nonzero integer difference has at most one ordered representation in \(B\),
by uniqueness of unordered sums. Hence for each \(\omega\ne\omega'\) at most
one pair \(b,b'\) satisfies \(b-b'=\omega'-\omega\). Equal shifts contribute
exactly \(sW\), giving
\[
 \sum_z n_z^2\le sW+W(W-1).                                  \tag{2}
\]
This counts collisions on the integer index line before projection.
[The interval-window count in Lemma 6](../upper-hosts/NOTES.md) ·
[Phal and Gemini, sliding-window identities](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

Let \(D\) be the residues at cyclic distance at most \(2\delta v\) from \(P\).
Each jump contributes at most \(4\delta v+1\) residues. For \(\omega\in\Omega\)
the cyclic distance from \(a=\phi(b)\) to \(a'=\phi(b+\omega)\) is at most
\(\delta v\). If their weights differ, a shortest path between them traverses
an edge \((p-1,p)\) with \(p\in P\). Thus \(a'\in D\), and in all cases
\[
 w(\phi(b))\le w(\phi(b+\omega))+\mathbf 1_D(\phi(b+\omega)).
\]
Sum over \(b,\omega\). The right side becomes the sum of \(n_z\) times each
of the two weights at \(\phi(z)\), for \(z\in[-\lfloor T\rfloor,L+\lfloor
T\rfloor)\cap\mathbb Z\). For either weight \(f\), injectivity on \(I_L\)
gives
\[
 \sum_{z\text{ in this interval}} f(\phi(z))^2
 \le \sum_{a\bmod v} f(a)^2+2\lfloor T\rfloor.
\]
The added indices each contribute at most one even if their images coincide.
Cauchy–Schwarz on each sum, (2), and division by \(W\) give (1). \(\square\)

## The mean for the eight-block profile

Extend \(q(x)\) by one off \(I_M\). The product defining \(1-y(a)\) may now
be taken over the whole residue class. A change from \(a-1\) to \(a\) requires
a change from \(q(x-1)\) to \(q(x)\) at some \(x\equiv a\bmod v\). The only
possible sites are \(\lceil iM/8\rceil\) for \(0\le i\le8\), including \(0\)
and \(M\). In particular \(R\le9\), which gives the claimed \(R\le11\)
for \(v\ge M/4\).

Take \(L\le v\le2M\), \(T=\lceil M^{7/8}\rceil\) and
\(\delta=M^{-1/8}\) for large \(M\). Distinct positive differences give
\(\binom{s}{2}\le L-1\), so \(s=O(m)\). The lower bound on \(W\) gives
\(W\ge M^{3/4}/2\). Thus the prefactor of (1) is \(1+O(M^{-1/4})\).
Both \(2T\) and \(R(4\delta v+1)\) are \(O(M^{7/8})\). Using
\(\sqrt{x+h}\le\sqrt{x}+\sqrt h\) and \(\sum y^2\le 2M\) gives
\[
 \sum_{b\in B} y(\phi(b))\le
 \sqrt{\sum_{a\bmod v}y(a)^2}+O(M^{7/16}).                    \tag{3}
\]
The implied constant is uniform in \(L,v,u,d,B\). The same estimate for
\(w\equiv1\) gives \(s\le\sqrt v+O(M^{7/16})\), hence \(s\le m/2+o(m)\)
for \(v<M/4\).

For \(t=v/M\ge1/4\), let \(q_*(x)=q_{\lfloor8x\rfloor}\) on \([0,1)\).
As in Theorem 9, set
\[
 y_t(z)=1-\prod_{j\ge0,\ z+jt<1}q_*(z+jt),\qquad
 J(t)=\int_0^t y_t(z)^2\,dz,\quad 0\le z<t .
\]
At \(z=a/M\) this is exactly \(y(a)\) for \(a\in I_v\).
The cuts for the half-open constant pieces are \(i/8\bmod t\)
for \(0\le i\le8\), together with the right endpoint \(t\). On each piece
the number of grid sites differs from \(M\) times its length by at most one.
It follows that \(\sum_a y(a)^2=MJ(t)+O(1)\) uniformly. For \(1<t\le2\)
the weight is \(1-q_*\) on \([0,1)\) and zero beyond, so
\(J(t)=J(1)=10709/40000\).

On \([1/4,1]\), \(J\) is continuous and affine between the ratios
\(i/(8h)\) in that interval with \(1\le i\le8,\ 1\le h\le4\). Indeed the
cuts are projected block ends, and their order or lift multiplicities can
change only at such a ratio. The intervening lengths vary affinely and
collapsing cells have zero length. Theorem 9 tabulates \(2J\), normalized
by \(M/2\). Evaluating \(J\) at the 11 endpoints gives
\[
 J_*=\max_{1/4\le t\le1}J(t)=J(3/4)=13822219/50000000 .
\]
Thus (3) is at most \((\sqrt{J(t)}+o(1))m\) when \(v\ge M/4\). Together
with the small-period bound, the mean is below \(0.52578\,m\) for all
sufficiently large \(M\), since \(1/2<\sqrt{J_*}<0.52578\).
[Theorem 9, moment table and proof](../upper-hosts/NOTES.md)

## Theorem H. Excluding the uncapped projections

Fix \(\tau=10^{-5}\) and \(\rho=1/500\). With probability at least
\(1-\exp(-\Omega(m))\) as \(M\to\infty\), \(A_M\) contains no seed \(S\)
with all the following properties.

* There are \(1\le L\le v\le2M\) and \(\phi(j)=u+dj\bmod v\) injective on \(I_L\).
* Some integer Sidon \(B_0\subseteq I_L\) has \(|B_0|\ge(1-\tau)\sqrt L\).
* \(d_v(S,\phi(B_0))\le\rho m\).

**Proof.** Such a description requires at least \(k-\rho m\) distinct
residues in \(\phi(B_0)\). Thus \(|B_0|\ge(\beta-\rho)m\), and
\(L-1\ge\binom{|B_0|}{2}\) forces \(L\ge aM\) for some absolute
\(a>0\) and all large \(M\). Apply the accepted interval cover after
translating \([1,L]\) to \(I_L\). Its hypotheses \(\tau\le1/100\) and
\(\sqrt L\ge10^{14}\tau^{-2}\) hold uniformly for these lengths eventually.
At each \(L\) it supplies at most
\(\exp(O_\tau(L^{1/3}(\log L)^{4/3}))=\exp(o(m))\) containers \(C\),
each of size at most \((1+96\tau)\sqrt L\), covering every eligible \(B_0\).
Discard containers containing no eligible set. In each remaining one fix
one such Sidon set \(B'\subseteq C\) before sampling \(A_M\). Then
\(|C\setminus B'|\le97\tau\sqrt L\).
[Interval covering theorem and its size hypothesis](../upper-large-deficit/NOTES.md)

Fix \(v,L,u,d,C\). Let \(X\) count the distinct fibres over \(\phi(C)\)
hit by \(A_M\). Its mean over \(\phi(B')\) is bounded by (3), and each
additional residue contributes at most one. Consequently for all large \(M\)
\[
 \mathbb E X \le 0.52578\,m+97\tau\sqrt{2}\,m
              < 0.52716\,m,\qquad
 k-\rho m \ge (\beta-\rho)m>0.52833\,m .
\]
Each fibre involves a disjoint set of independent host bits. Hence \(X\)
is a sum of at most \((1+96\tau)\sqrt{2}\,m<2m\) independent indicators.
The gap exceeds \(m/1000\), so Hoeffding's upper tail is at most
\(\exp(-m/10^6)\) for \(X\ge k-\rho m\). There are \(O(M^4)\) choices of
\((v,L,u,d)\), taking \(u,d\) modulo \(v\). Multiplying by the uniform
container count keeps the total failure probability \(\exp(-\Omega(m))\).
If a seed in the class survived, any container for its \(B_0\) would have
at least \(|\pi_v(S)\cap\phi(B_0)|\ge k-\rho m\) occupied residues. \(\square\)

The same event excludes all smaller deficits and edit budgets by inclusion
in this fixed class. In the notation (3∞) the allowances proved here are
\(\tau\le10^{-5}\) and at most \(m/500\) edits. The larger allowances
\(1/300\) and \(m/100\) in the earlier definition remain outside this
estimate. [Definition of (3∞)](../upper-structured-stability2/NOTES.md)

**Thinned paired lifts.** Take any prime \(p\ge k+1\), write \(L=p(p-1)\)
and let \(B_0\) be the representatives in \(I_L\) of a full translated
Ruzsa set modulo \(L\). It is integer Sidon and has
\(|B_0|/\sqrt L=(p-1)/\sqrt L=\sqrt{1-1/p}\to1\) uniformly for
\(p\ge k+1\). Thin to any \(k\) labels and choose one available site \(r\)
or \(r+w\) per label in \(I_M\), with \(w=2L-1\). Reducing modulo \(w\)
recovers all \(k\) labels in the full \(B_0\), so \(d_w=0\) for the identity
progression. Theorem H applies whenever \(w\le2M\), in particular to every
template with even one genuine pair of sites, since then \(w<M\). This covers
the thinned paired lifts of §6 for arbitrary thinning and every prime
admitting such a pair. If only lower lifts
are used, one can also take \(v=L\) whenever \(L\le2M\). A formal choice
\(L>2M\) supplies neither two available lifts nor an ambient period in the
theorem's range. [The paired-lift construction, Theorem A](../upper-structured-stability/NOTES.md)
· [Thinning question, §6](../upper-structured-stability2/NOTES.md)
· [Park, Ruzsa's cyclic construction](https://doi.org/10.5281/zenodo.24528338)

## What happens with two distinct residues per label

For \(e\ne0\bmod v\), the hit weight of \(F_a\cup F_{a+e}\) is
\(w_e(a)=1-(1-y(a))(1-y(a+e))\). Its jumps lie in \(P\cup(P-e)\) for
\(P\) the jump set of \(y\). Lemma 6′ therefore applies, with the squared
norm of \(w_e\). The new mean can exceed \(\beta m\) even when the pairs
for **all** \(j\in I_L\) are disjoint.

Indeed, take odd primes \(p\to\infty\), \(L=p(p-1)\), and \(v=M=2L\).
Use \(\phi(j)=2j\bmod M\) and an odd \(e\) with \(|e-M/4|\le1\).
The pairs \(\{2j,2j+e\bmod M\}\) match the even residues bijectively to
the odd residues. Each block contains \(L/8+O(1)\) even starts, and their
partners lie two blocks later cyclically except at \(O(1)\) sites near the
block ends. Hence the mean hit probability over **all** labels tends to
\[
 H=1-\tfrac18\sum_{i=0}^7 q_i q_{(i+2)\bmod8}=3037/4000>3/4 .
\]
Average over all cyclic translates of the full Ruzsa set in
\(\mathbb Z/L\mathbb Z\). Each label is used by exactly \(p-1\) translates.
Some translate therefore has mean at least \((p-1)(H+O(1/M))\).
Its representatives are integer Sidon of density \(\sqrt{1-1/p}\) on the
\(\sqrt L\) scale. As \((p-1)/m\to1/\sqrt2\), the limiting lower bound on
the mean divided by \(m\) is \(H/\sqrt2>\beta\).

The Sidon property of a transversal requires additional information.
For example, take \(p=101\), \(M=20200\), \(e=5051\) and translate the
Ruzsa set with primitive root \(2\) by \(115\bmod10100\). The mean is
exactly \(94299/1250>\beta\sqrt{20200}\). Four distinct labels
\(1783,3607,15,324\) allow the choices \(3566+7214=5081+5699\).
Thus this system has a transversal with a repeated sum. Turning a large
number of occupied pairs into a Sidon seed would require a further argument.

## Reproduction and sources

From the repository root run

    python3 -I -S -B experiments/erdos530/upper-fibre-uncapped/check.py
    scripts/check.sh

The checker uses the standard library and the accepted Ruzsa construction.
It computes \(J\) by projected intervals and compares the endpoint values
to exact lattice sums. It checks (1), (2), the jump comparison and both
extension bounds on finite Sidon sets, including nonunit steps, short and
wrapped windows, empty fibres and rounding at block boundaries. All numerical
comparisons use rationals. The repository build checks the existing Lean
development. [Checker](check.py) · [Ruzsa test data generator](../upper-stability/verify_independent.py)

The offline references include Phal and Gemini on interval windows and
one-step containers, Park on Ruzsa templates, and Bailleul and Riblet on
Freiman compression and Singer covering. Broader literature and priority
remain unchecked. [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
· [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181)
