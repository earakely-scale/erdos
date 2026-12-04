# Doubling fibres with distinct differences in Erdős #530

Let $s(A)$ be the largest size of a Sidon subset of a finite real set $A$. Pair sums include repeated summands. Write $N=|A|$, $R=\binom N2$, and $E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}$.

**Theorem 1.** For every fixed $C>0$, uniformly over sets with $E(A)\le C N^{5/2}$,

$$
s(A)\ \ge\ \left(\frac{2}{3\sqrt3}+
                  \frac{1}{9\sqrt3+6C}-o_C(1)\right)\sqrt N .
\tag{1}
$$

At $N=10^6$ the finite bound below gives **395** elements for $C=14$ and **387** for $C=100$. Park's finite bound at the same prime gives 385 for arbitrary inputs. The October 2026 sidon-palomar report proves the universal asymptotic coefficient $c_0=2/(3\sqrt3)$ by Singer extraction. Park's independent proof uses Ruzsa's template. The energy refinements here are paper proofs with an exact arithmetic checker. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorems 1 and 3](https://doi.org/10.5281/zenodo.24528338)

## Comparing the two energy bounds

For every fixed $C>0$ and $E(A)\le C N^{5/2}$, the two proofs together give

$$
\frac{s(A)}{\sqrt N}\ \ge\
\max\left\{\frac34(2/C)^{1/3},\quad c_0+\frac{1}{9\sqrt3+6C}\right\}-o_C(1).
$$

The first coefficient comes from independent sampling in Proposition 10.5 of the October report. With $p=(2/C)^{1/3}/\sqrt N$, its error in $s(A)$ is at most $C^{-1/2}N^{1/4}$ for sufficiently large $N$. Its energy counts ordered quadruples, as does (1). The integer model below preserves this count, so the estimate applies to real sets. Alteration alone exceeds $c_0$ exactly when $C<2187\sqrt3/256=14.7968559\ldots$. [October report, Proposition 10.5](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1890-L1969)

The two coefficients cross once, at $C\approx13.67590$. To see this, put $a=9\sqrt3$, $t=6C$ and $D=c_0+1/(a+t)$. Then $C^{1/3}D$ increases from zero to infinity, since $D+3CD'=c_0+(a-2t)/(a+t)^2>c_0-2/a>0$. Thus alteration gives the larger coefficient below the crossing and (1) above it. At $C=14$ they give approximately $0.39206847$ and $0.39494150$, respectively. The $25/64$ estimate in the small-doubling note uses a different sampling probability for the same alteration. [Small doubling, §5](../lower-small-doubling/NOTES.md#5-what-remains-for-large-doubling)

## A finite bound from the difference multiplicities

For a positive difference $d$ of $A$, put $r_d=\#\{(x,y)\in A^2:y-x=d\}$. Each unordered pair contributes to one $r_d$. For an integer $m\ge1$, let $S$ be a nonempty Sidon subset of $\mathbb Z/m\mathbb Z$ of size $b$, and put

$$
w_b(r)=\min\left\{\frac13,\frac{b}{b+r-1}\right\}\qquad(r\ge1).
$$

**Theorem 2.** With sums indexed by the positive differences of $A$,

$$
s(A)\ \ge\ b\left(\frac{N}{2m}-\frac{R}{4m^2}
             +\frac{1}{4m^2}\sum_d r_d\,w_b(r_d)\right).
\tag{2}
$$

**Compression.** An integer model can preserve the order and all the multiplicities used here. Write the elements of the rational span of $A$ in a rational basis $v_1,\ldots,v_s$. The real functional on coordinates with coefficients $(v_i)$ realizes the given order on the finite set $A\cup(A+A)\cup(A-A)\cup\{0\}$. All its strict comparisons persist in an open neighborhood of $(v_i)$. Choose rational coefficients in this neighborhood and multiply by a common positive denominator for the images of $A$. The resulting linear map preserves equalities, reflects pair-sum equalities and carries the positive differences bijectively to those of the integer model with their multiplicities. A Sidon set in the model pulls back with the same size. [Park, §2](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet, §2](https://arxiv.org/abs/2605.03181)

On the integer model take independent uniform $\theta,\phi\in\mathbb R/\mathbb Z$. Give $x$ label $j$ if $z_x=x\theta+\phi\bmod1$ belongs to $[j/m,j/m+h)$, where $h=1/(2m)$ and $0\le j<m$. Discard points outside these windows. Each $z_x$ is uniform. For $x\ne y$, $z_x$ is independent of $\theta$, and $(y-x)\theta$ is uniform, so $(z_x,z_y)$ is uniform on the two-torus. The probability of a given label is $h$ for a single point and $h^2$ for both members of a given pair.

If four retained inputs satisfy $x+y=u+v$, then $z_x+z_y-z_u-z_v$ is an integer in real representatives. Write $mz_x=j_x+e_x$ with $0\le e_x<1/2$ for each retained input. The difference of the two sums of errors is an integer of absolute value less than one. It vanishes, giving $j_x+j_y=j_u+j_v\bmod m$. We will use only this preservation of equal sums and the single and pair probabilities. [Torus compression, Lemmas 1–4](../NOTES.md)

**Lifting two points.** Translate $S$ by an independent uniform $t\in\mathbb Z/m\mathbb Z$. Take one point from each occupied label in $S+t$. Among the selected fibres of size exactly two, take the second point in one fibre per distinct positive gap between its two inputs. The resulting set is Sidon. In fact an equality of pair sums gives the same unordered pair of labels on both sides. Within one label, at most two real numbers have been kept and their possible pair sums are distinct. For two different labels, match the summands by label. A nontrivial equality would give two nonzero differences of the same absolute value, one in each fibre. Our choice gives distinct gaps. Conversely, doubling two fibres with the same gap produces an equality by exchanging endpoints. Thus the number of distinct gaps is exactly the available bonus under this rule.

**Averaging over translates.** Fix the compression. For a difference $d$, let $n_d$ count all size-two fibres with gap $d$, before selecting the translate. If $n=n_d>0$ and $X$ counts how many of these labels are selected, then

$$
\mathbb E_t X=\frac{bn}{m},\qquad
\mathbb E_t X^2\le\frac{bn+n(n-1)}{m}.
$$

Indeed, two distinct labels lie together in at most one translate. Two such translates would give two ordered representations of their nonzero difference in $S-S$. Equality $s_2-s_1=s_4-s_3\ne0$ and the Sidon property applied to $s_2+s_3=s_4+s_1$ force the representations to coincide. Cauchy–Schwarz applied to $X\mathbf1_{X>0}$ now gives

$$
\Pr_t(X>0)\ \ge\ \frac{bn}{m}\frac{b}{b+n-1}
              \ \ge\ \frac bm n_d\,w_b(r_d),
\tag{3}
$$

since $n_d\le r_d$. The last bound is zero when $n_d=0$. This calculation conditions on the entire compression, so it needs no independence between collisions of different input pairs.

Proposition 9.1 of the October report already doubles one selected fibre per distinct gap and uses Cauchy–Schwarz over Singer translates. Its assignment allows any one pair per nonsingleton fibre. Retaining one point in each fibre of size at least three makes its assigned counts equal to our $n_d$. For a Singer set with $b=q+1$, its per-gap bound then equals the first lower bound in (3). Here that estimate also holds for arbitrary cyclic Sidon templates. The additional step giving a gain for every fixed $C$ is to average over compressions, paying for pairs in larger fibres with the occupancy surplus below, and to control the result by the global multiplicities in (4). [October report, Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1275-L1335)

**Pairs in larger fibres.** Write $k_j$ for the size of label $j$, $H$ for the number of occupied labels, and $\Gamma=\sum_{j:k_j>0}\binom{k_j-1}{2}$. The identity $\mathbf1_{k>0}=k-\binom{k}{2}+\binom{k-1}{2}$ for $k\ge1$, with zero contribution at $k=0$, gives

$$
\mathbb E H=m(Nh-Rh^2)+\mathbb E\Gamma .
$$

Let $c_d$ count all pairs of gap $d$ in a common retained label. Then $\mathbb E c_d=mh^2r_d$. Of these pairs, $c_d-n_d$ occur in fibres of size at least three. Each such fibre of size $k$ contributes $\binom{k-1}{2}\ge\binom{k}{2}/3$ to $\Gamma$. As $w_b\le1/3$, pointwise $\Gamma\ge\sum_d w_b(r_d)(c_d-n_d)$. The expected number of selected occupied labels is $(b/m)\mathbb E H$. Adding (3) for every gap pays for the remaining $n_d$ terms, and the expected size of the lift is at least $b(Nh-Rh^2+h^2\sum_d r_d w_b(r_d))$. Its maximum is at least its expectation, proving (2). [Exact occupancy identity (0.2)](../dichotomy/NOTES.md)

The same finite expression with $h=L/P$ holds in Park's prime-field model. Take a prime $P$ larger than the integer diameter, $L=\lfloor P/(2m)\rfloor$, and uniform $u,v\in\mathbb F_P$. The representatives of $ux+v$ in $[0,mL)$ receive their residue modulo $m$ as label. Each label has $L$ residues and a pair of distinct inputs has independent uniform images, including the outcomes with $u=0$ in the sampling space. Sums of retained representatives lie in $[0,P)$, so equal input sums give equal label sums. The preceding proof applies verbatim with these probabilities. Letting $P\to\infty$ gives (2) as well. [Park, occupancy lemma](https://doi.org/10.5281/zenodo.24528338)

## Energy and a positive proportion of pairs

For $N\ge2$, counting ordered differences gives $\sum_d r_d=R$ and $E(A)=N^2+2\sum_d r_d^2$. Since $w_b(r)\ge 1/(3+(r-1)/b)$, weighted Cauchy–Schwarz gives

$$
\sum_d r_dw_b(r_d)\ \ge\
\frac{R}{3+\sum_d r_d(r_d-1)/(bR)}
=\frac{R}{3+(E(A)-2N^2+N)/(bN(N-1))}.
\tag{4}
$$

Take the least prime $q\ge\sqrt{3N}/2$. The prime number theorem gives $q\sim\sqrt{3N}/2$. Put $m=q(q-1)$ and $b=q-1$. Ruzsa's cyclic Sidon set of this size is the graph of $i\mapsto g^i$ in $\mathbb Z/(q-1)\mathbb Z\times\mathbb F_q$, for a primitive root $g$. Equal graph pair sums determine both the sum and product of the two field elements and hence their unordered pair. The Chinese remainder theorem identifies this group with $\mathbb Z/m\mathbb Z$. These are Park's choices. [Park, §§2–3](https://doi.org/10.5281/zenodo.24528338)

We have $m/N\to3/4$ and $b/\sqrt N\to\sqrt3/2$. The first two terms of (2), divided by $\sqrt N$, tend to $2/(3\sqrt3)$, and $bR/(4m^2\sqrt N)\to1/(3\sqrt3)$. Under the energy hypothesis in (1), the last term in the denominator of (4) is at most $2C/\sqrt3+o_C(1)$. This proves (1), including uniformity since $q$ depends only on $N$. In particular half of the displayed gain gives an eventual bound without the $o_C(1)$. At $N=10^6$ one may use $q=863$, $m=743906$, $b=862$ in (2) and (4). For $C=14,100$ the respective lower bounds before rounding are $394.7880\ldots$ and $386.3037\ldots$.

**Corollary 3.** Fix $\rho>0$ and $K>0$. If at least $(\rho-o(1))R$ unordered pairs have a gap $d$ with $r_d\le K\sqrt N$, then

$$
\frac{s(A)}{\sqrt N}\ \ge\ \frac{2}{3\sqrt3}
+\frac{\rho}{3\sqrt3}\min\left\{\frac13,\frac{1}{1+2K/\sqrt3}\right\}-o(1).
\tag{5}
$$

Indeed these pairs alone contribute at least their count times $\min\{1/3,b/(b+K\sqrt N-1)\}$ to the sum in (2). The other terms are nonnegative. The hypothesis concerns the fraction of *pairs*, so each gap is weighted by its number of representations.

For an example outside every fixed energy bound in (1), let $\ell=\lfloor n^{9/10}\rfloor$ and take $[1,\ell]\cap\mathbb Z$ together with $3\ell\,2^i$ for $0\le i<n$. Then $N=n+\ell$. Each positive difference involving one of the $n$ isolated points is simple. Between two such points the gap is $3\ell\,2^i(2^{j-i}-1)$ with $i<j$. Dividing by $3\ell$ and reading the 2-adic valuation recovers $i$, then the odd factor recovers $j$. A mixed difference identifies its interval point by its nonzero residue modulo $3\ell$, then its isolated point, and it exceeds the interval diameter. Thus $1-o(1)$ of the pairs have multiplicity one, while the energy is of order $N^2+\ell^3$. In particular $E(A)/N^{5/2}\to\infty$ and $E(A)/N^3\to0$.

## The remaining low-energy regime

For any Sidon lift from the selected labels, even allowing arbitrary fibre sizes and choices depending on the phases, let $J$ be the number of points in excess of the number of labels it uses. In each used fibre take its minimum as anchor. The positive gaps from anchors to extra points are all distinct by the Sidon property. In the torus model a gap $d$ occurring in any retained fibre requires $\|d\theta\|<1/(2m)$, an event of probability $1/m$. Also the expected number of selected colliding pairs with that gap is $br_d/(4m^2)$. The union bound gives

$$
\mathbb E J\ \le\ \sum_d\min\left\{\frac{1}{m},\frac{br_d}{4m^2}\right\}.
\tag{6}
$$

In Park's field model the same-label event for a pair of gap $d$ requires $ud\bmod P$ to be one of the residues $jm$ with $|j|<L$. Since $P$ exceeds the diameter, $ud$ is uniform. For $L\ge1$ the event has probability at most $(2L-1)/P\le1/m$, and the corresponding second bound is $br_d(L/P)^2$. If $L=0$ the lift is empty.

This refines the bound $|(A-A)_+|/m$ for unselected labels. For $m\asymp N$, $b\asymp\sqrt N$, suppose that for every fixed $K$ the fraction of pairs with $r_d\le K\sqrt N$ tends to zero. Those pairs contribute $o_K(\sqrt N)$ in (6). There are at most $R/(K\sqrt N)$ heavier gaps, contributing $O(\sqrt N/K)$ in total. Letting $K\to\infty$ proves $\mathbb E J=o(\sqrt N)$. A sequence approaching $c_0$ must have this vanishing fraction by (5), $E(A)/N^{5/2}\to\infty$ by (1), and $E(A)/N^3\to0$ by the accepted positive-energy theorem. The surplus from occupied labels can still be large in this regime. A uniform gain for all low-energy sets remains open. [Bound on extra representatives, §1 of “Beyond $2/(3\sqrt3)$?”](../NOTES.md) · [Positive-energy theorem, §3](../lower-small-doubling/NOTES.md)

Here is a family where the upper bound on extra representatives applies. For $k\ge2$ set $L=k^2$ and

$$
A_k=\{\,2L\,2^i+j:0\le i<k,\ 0\le j<L\,\},\qquad N=k^3 .
$$

The nonzero ordered differences of block indices $2^i-2^{i'}$ are distinct. Their bands after scaling by $2L$ and adding offsets $-(L-1),\ldots,L-1$ are disjoint, including from the band at zero. In each nonzero band the ordered multiplicities are $L-|u|$ at offset $u$. In the zero band they are $k(L-|u|)$. Summing their squares and counting positive differences gives

$$
E(A_k)=(2k^2-k)\frac{2L^3+L}{3}\sim\frac43 N^{8/3},
\qquad |(A_k-A_k)_+|=L-1+\binom{k}{2}(2L-1).
$$

Thus at $m\asymp N$ even arbitrary extra representatives contribute only $O(N^{1/3})$ in expectation. This also holds for every injective integer model preserving pair sums on a restriction of at least $\alpha N$ points, for fixed $\alpha>0$ and $m$ proportional to the restriction size. Indeed $y-x=v-u$ implies $y+u=v+x$, so a single positive source gap can produce at most one absolute gap in the model. Restricting or changing the model therefore gives at most $|(A_k-A_k)_+|$ positive gaps in (6).

The sets themselves have $s(A_k)\ge(1-o(1))\sqrt N$. In an equal pair sum the two offsets have sum less than $2L$, so the block-index sums agree. Binary expansion recovers the unordered pair of powers, including a repeated power. Consequently the bijection $2L\,2^i+j\mapsto iL+j$ onto $[0,N-1]\cap\mathbb Z$ preserves equal pair sums. A cyclic Ruzsa set for a prime $q\le\sqrt N$, $q\sim\sqrt N$, has representatives in this interval and pulls back to $q-1$ Sidon points. This exhibits the limitation of the averaged extra count on sets of intermediate energy.

## Reproduction and sources

From the repository root run

~~~sh
python3 -B experiments/erdos530/lower-low-energy/check_differences.py
~~~

The checker enumerates 7,102 choices of a cyclic template and a set of labels in (3). It tests pair sums on every lift from two complete prime-field experiments (17,989 outcomes) and integrates two small torus examples over 2,376 phase cells of exact rational area. In the $P=43$, $m=7$ example the selected fibres can be $\{0,7\},\{1,8\},\{3,17\}$. Doubling the first and third gives the Sidon set $\{0,1,3,7,17\}$. Doubling all three gives $0+8=1+7$. The script also checks the numerical bounds and the two families above.

The October report also bounds the expected number of extra representatives by $|(A-A)_+|/m$ after Proposition 9.1. Equation (6) adds the multiplicity bound for selected labels. Phal and Gemini construct hosts giving an upper coefficient strictly below one for the same problem. The literature comparison uses the offline sources. [October report, §9](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1325-L1335) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
