# Additive energy improves the binary projection bound

Let \(X\) be a nonempty set of \(h\) distinct points in a finite vector
space over \(\mathbb F_2\). Write
\[
 n_X(w)=\#\{(a,b)\in X^2:a+b=w\},\qquad
 E(X)=\sum_w n_X(w)^2,\qquad e(X)=E(X)/h^3.
\]
Pairs are ordered and may repeat a point. Since \(n_X(w)\le h\) and
\(\sum_w n_X(w)=h^2\), we have \(0<e(X)\le1\).

**Theorem 1.** Let \(0<\eta\le e(X)\). For every power of two
\(m\le3h/\eta\) there is a linear map from the source space to a binary
space of size \(m\) such that
\[
             |L(X)|\ \ge\
       m\bigl(1-\exp(-(1+\eta^2/64)h/m)\bigr).                 \tag{1}
\]
The ordinary binary projection bound has exponent \(h/m\). The
improvement uses the energy of the original labels, which may acquire
new equalities under a projection.
[Binary projection theorem](NOTES.md#1-choosing-the-kernel)

### Two finite counting estimates

For any linear map \(P\) with \(k=|P(X)|\),
\[
             E(P(X))\ge E(X)-4(h-k)h^2.                       \tag{2}
\]
Choose one representative in each image fibre. An equality of two
ordered pair sums involving a discarded point can be specified by its
slot, that point and two other entries. The fourth entry is then forced.
At most \(4(h-k)h^2\) equalities are lost. Different surviving ordered
quadruples have different images, and linearity preserves their
equalities. This proves (2).
[Accepted bound for adjoining points](../../../../ErdosSwarm/Erdos530DigitEnergy.lean)

Suppose a binary space has size \(v\), and \(Y\) occupies \(0<k<v\)
points. There is a nonzero direction \(z\) with
\[
              n_Y(z)\,k(v-k)\ \le\ k^3-E(Y).                  \tag{3}
\]
Indeed, putting \(u=\min_w n_Y(w)\), sum
\((n_Y(w)-u)(k-n_Y(w))\ge0\) over all \(w\). The sum of the
multiplicities is \(k^2\). This yields (3) for a minimizing direction.
It is nonzero because \(n_Y(0)=k\) and the mean \(k^2/v\) is smaller.
Projection along \(z\) replaces each pair \(\{a,a+z\}\subseteq Y\) by
one point and keeps each singleton. The number of occupied cells is
\(k-n_Y(z)/2\). In the quotient of size \(v/2\), the missing fraction is
\[
                  1-2k/v+n_Y(z)/v.                            \tag{4}
\]

### Proof of Theorem 1

Choose the smallest power of two \(v\ge6h/\eta\), so
\(6h/\eta\le v<12h/\eta\). The accepted projection theorem gives a
linear map \(P\) to a space of size \(v\) with
\[
 k=|P(X)|\ge v(1-e^{-h/v}),\qquad
 0\le h-k\le h^2/(2v).
\]
The second bound uses \(e^{-t}\le1-t+t^2/2\) for \(t\ge0\), obtained
by integrating \(e^{-s}\ge1-s\) on \([0,t]\). This choice also works
when the initial space is smaller than \(v\), where an injection
suffices. In particular \(11h/12\le k\le h<v\).
[Dimension-free initial projection](../../../../ErdosSwarm/Erdos530BinaryProjection.lean)

Put \(Y=P(X)\), \(e'=E(Y)/k^3\), and \(p=k/v\). By (2),
\[
 E(Y)\ge(\eta-2h/v)h^3\ge(2\eta/3)h^3,\qquad
 e'\ge2\eta/3,\qquad p\le\eta/6.
\]
By (3) some \(z\ne0\) satisfies
\[
 n_Y(z)\le\frac{k^2}{v}\frac{1-e'}{1-p}
 =\frac{k^2}{v}\left(1-\frac{e'-p}{1-p}\right)
 \le(1-\eta/2)\frac{k^2}{v}.
\]
Substitution in (4) bounds the new missing fraction \(b\) by
\[
 b\le (1-p)^2-\tfrac{\eta}{2}p^2
    \le \exp(-2h/v-\tfrac{\eta}{2}p^2).
\]
For the last inequality use \(1-p\le e^{-h/v}\). For \(0<U\le1\)
and \(t\ge0\), \(U-t\le U(1-t)\le Ue^{-t}\). Take
\(U=e^{-2h/v}\), \(t=\eta p^2/2\).

The hypothesis on \(m\) gives \(m\le v/2\). The accepted surjective
projection bound gives a map from this quotient to \(m\) cells whose
missing fraction is at most \(b^{v/(2m)}\). The three maps compose.
Their final missing fraction is at most
\[
 \exp\left[-\frac hm\left(1+\frac{\eta k^2}{4 v h}\right)\right].
\]
Since \(k\ge11h/12\) and \(v<12h/\eta\),
\(\eta k^2/(4vh)\ge(121/6912)\eta^2>\eta^2/64\).
This proves (1), including \(m=1\).
[Surjective projection and the kernel-size exponent](NOTES.md#1-choosing-the-kernel)

### Sidon subsets of a real restriction

Let \(C\) be a set of \(h>0\) real points with an injective binary
labelling \(f\) preserving equal pair sums, including doubles.
Write \(X=f(C)\) and \(s(A)\) for the largest strict Sidon subset size of
a finite real set \(A\supseteq C\). One can take one representative
of each distinct symbol computed on any \(B\) between \(C\) and \(A\).
The span of the finitely many labels is a finite binary space.

**Corollary 2.** With the coefficient \(c\) of the binary restriction
theorem, \(C\) contains a strict Sidon subset of size at least
\[
                      c\sqrt{(1+e(X)^2/64)h}.                  \tag{5}
\]
Any certified \(0\le\eta\le e(X)\) gives the same bound with \(\eta\)
in place of \(e(X)\), by monotonicity. Labels computed
on \(B\) may be used on an injectively labelled section \(C\subseteq B\);
the selected Sidon points then all belong to \(C\).
The same bound holds with \(e(X)\) replaced by
\(T(C)/h^3\), where \(T(C)\) counts sextuples satisfying the simultaneous
sum and difference conditions of the weighted-pairs theorem.
[Dyadic coefficient](NOTES.md#3-the-dyadic-coefficient) ·
[Sextuples bounded by label energy](WEIGHTED_PAIRS.md#3-the-intrinsic-six-variable-count)

**Proof.** Set \(H=(1+e(X)^2/64)h\). Let \(x\) be the root in \((0,1)\)
of \(x+x^2+x^3=1\), and put \(a=-\log x\), so \(1/2\le a\le1\).
Since \(H\ge1\), there is a power of two \(q\ge1\) with
\(a\le H/q^2<4a\). Then \(q^2\le2H\le(65/32)h\le3h/e(X)\).
For \(q\ge2\), identify the target with \(\mathbb F_q^2\). A vertical
translate of the weak Sidon cubic contains at least \(|L(X)|/q\)
occupied cells. The accepted extraction proof selects one source point
per hit and yields a strict real Sidon set. For \(q=1\) a singleton
suffices. Thus the chosen size is at least \(q(1-e^{-H/q^2})\).
The dyadic coefficient proof gives
\((1-e^{-\lambda})/\sqrt{\lambda}\ge c\) for every real
\(\lambda\in[a,4a]\). Apply it with \(\lambda=H/q^2\) to obtain (5).
The sextuple version follows from \(T(C)\le E(X)\).
[Cubic extraction with doubled summands](NOTES.md#2-lifting-a-binary-cubic)

**Corollary 3.** Let \(N_j=|A_j|\to\infty\) and
\(s(A_j)/\sqrt{N_j}\to c_0=2/(3\sqrt3)\). For any choices of sections
and labellings as above, with sizes \(h_j\) and energies \(e_j\),
\[
     \limsup_j\frac{h_j}{N_j}(1+e_j^2/64)
     \ \le\ \frac{4}{27c^2}.                                  \tag{6}
\]
Indeed the expression inside the limsup is bounded pointwise by
\((s(A_j)/\sqrt{N_j})^2/c^2\) when \(N_j>0\). The same proof allows
the supremum over all choices at each \(j\), with empty sections given
weight zero. If \(h_j/N_j\to4/(27c^2)\), (6) forces \(e_j\to0\)
because any subsequence with \(e_j\ge\eta>0\) would exceed the cap. In
particular the conclusion applies to maximizing restrictions when their
class density tends to the cap. If \(e_j\ge\eta>0\) eventually, the
density cap improves by the factor \(1/(1+\eta^2/64)\).
[Finite and limiting density cap](../../../../ErdosSwarm/Erdos530BinaryDensity.lean)

There is also a consequence for the sharpness example in Theorem 6 of
the binary note. On its integer sets the best number of occupied cells
divided by \(q\sqrt N\), over all whole-set maps and \(q\ge2\), tends
to \(c\). The proof above attains (5) already in the average number of
hits over vertical translates. Along any sequence of injective whole-set
binary labellings their normalized energies must therefore tend to zero.
The optimizing scale in the proof goes to infinity with \(N\), so the
singleton case drops out.
[Whole-set sharpness example](NOTES.md#5-sharpness-on-the-modular-space-of-a-real-set)

On \([0,4]\cap\mathbb Z\), the binary symbols alternate between two
classes. On the restriction \(C=\{0,1,3,4\}\), the two ternary digits
give all four binary labels, with \(h=4\) and \(E(X)=64\). For example,
doubling any of the four labels gives zero. Formula (5) uses the energy
on the chosen distinct labels. Deriving a uniform gain for all sets
with popular differences in the middle energy range remains open.

For a full binary space \(e(X)=1\). At \(h=m=256\), the guaranteed
number of occupied cells rises from \(162\) to \(164\) after rounding
up. On the \(13\)-digit proper cube, the two coefficient bounds give
respectively \(53\) and \(54\) Sidon points after rounding up. These
numbers compare the bounds in (1) and (5) with their predecessors.
A full input space of the same size as the target can itself use the
identity projection.

The gain can also exceed the dimension-dependent vacancy bound (3) of
the earlier binary note on the affine span of the given labels. In a
binary space of size \(v=M2^r\), take a subspace of size \(M=2^{16}\)
and \(r=12\) further points whose cosets form a basis of the quotient.
The set \(X\) spans the ambient space, has \(h=M+r=65{,}548\) points,
and has energy
\[
                      E(X)=M^3+6rM+3r^2-2r .
\]
Indeed each extra point occurs an even number of times in a zero-sum
quadruple. With exactly two entries outside the subspace there are six
choices of their slots, \(r\) choices of their common value and \(M\)
choices for the common inside value. Four outside entries contribute
\(r+6\binom r2\). The binary coordinates give sum-preserving labels
on the real set encoded by the same words in base three.

At \(q=256\), the old bound for the average number of cubic hits is
\(q(1-(1-h/v)^{4096})\in(161,162)\). Equation (1) gives
\(q(1-e^{-(1+e(X)^2/64)h/q^2})\in(163,164)\). At smaller dyadic
scales a translate has at most \(128\) cells. At larger scales the
average is at most \(h/512<129\). Thus optimizing the old numerical
bound on these whole-set labels gives \(162\) after rounding, while
the energy bound gives \(164\). The subspace alone also permits a
separate extraction of \(256\) points by the identity projection.
[Earlier finite-space formula](NOTES.md#1-choosing-the-kernel)

The October sidon-palomar report gives the earliest universal
\(2/(3\sqrt3)\) proof in the offline collection and uses modular point
classes in odd characteristic. Park gives another proof of the
universal coefficient. Bailleul and Riblet developed the cyclic
compression and covering method, and Phal and Gemini proved an upper
bound strictly below one. Literature checking was limited to the
offline collection. [October report, Proposition 7.2](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L752-L794) ·
[Park](https://doi.org/10.5281/zenodo.24528338) ·
[Bailleul and Riblet](https://arxiv.org/abs/2605.03181) ·
[Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

### Verification

Lean proves (1)–(6), including the identity (4), the identification of
the sextuple theorem's label energy with \(E(X)\) for injective labels,
the empty-source Sidon bound and the vanishing normalized energy at
the density cap. The proof of (5) also applies to any source with
injective doubling. The Lean fixture independently certifies the
ceilings \(162\) and \(164\) at \(h=m=256\). The additional supremum
over labellings follows on paper from the pointwise bound. The application to the sharpness
construction uses the paper proof of Theorem 6 of the binary note.
[Lean proofs](../../../../ErdosSwarm/Erdos530BinaryEnergyProjection.lean) ·
[Root-import checks](CheckEnergyProjection.lean)

From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check_energy_projection.py
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check.py
python3 -ISB experiments/erdos530/lower-middle-energy2/binary-projection/check_weighted_pairs.py
scripts/check.sh
lake env lean experiments/erdos530/lower-middle-energy2/binary-projection/CheckEnergyProjection.lean
~~~

The new checker counts ordered pairs directly on all \(65{,}809\)
nonempty subsets of binary spaces of dimensions zero through four.
It checks (2) and (4) along every nonzero direction, (3) at a
minimizing direction, and (1) at \(385{,}408\) set/target choices.
Exponential comparisons use rational Taylor bounds. On a union of
two subspaces in dimension fourteen, the initial projection retains
\(380\) of \(382\) labels in \(8192\) cells. Even the best next
direction has eight ordered overlaps and loses four more cells.
[Exact checker](check_energy_projection.py)
