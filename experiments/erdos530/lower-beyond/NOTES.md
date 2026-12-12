# The third moment in Sidon extraction

Consider the least occupation probability consistent with the support $0,\ldots,n$ and the first three moments of one affine cell. Its optimal leading coefficient for Sidon extraction is exactly $c_0=2/(3\sqrt3)$, the two-moment coefficient. This holds uniformly over integer inputs and allows the modulus and retention width to depend on the input. At the classical modulus $m\sim3n/4$ with half-width retention, the third moment adds at most $\sqrt2/3+o(1)<1/2$ point to the unrounded certificate.

Three distinct integers land in any specified circle arc of width $h$ with probability at least $(25/27)h^3$, and the factor is sharp even along Singer moduli. Controlling the size of the cell **seen by a triple that hits** converts this into a gain. For example, if the fourth binomial moment is at most a quarter of the third at the classical load, the lower coefficient is at least $349\sqrt3/1458$, about $0.4146$. The unrestricted lower-bound improvement remains open.

## The cell and its three-point probability

Let $A\subset\mathbb Z$, $|A|=n\ge3$, and let $\theta,t$ be independent uniform circle variables. Write $X_a=a\theta+t\bmod1$ and let $R$ count the $X_a$ in one specified arc of length $0<h\le1$. The location of the arc can be absorbed into $t$. Distinct pairs of phases are independent uniform, giving

$$
\mu=\mathbb ER=nh,\qquad V=\mathbb E\binom R2=\binom n2h^2.
$$

In the extraction, the arc for label $j$ is $[j/m,(j+\delta)/m)$ with $0<\delta\le1/2$, so $h=\delta/m$. Equal pair sums of retained points give equal label sums modulo $m$, since the difference of the two sums of rounding errors has absolute value less than one. A uniform translate of a cyclic Sidon template of size $b$ therefore gives a Sidon subset of expected size $b\Pr(R>0)$ by taking one point per occupied selected label. Sidon includes repeated summands. The integer argument applies after an injective, sum-preserving integer modelling of a finite real input. [Affine compression, Singer extraction and real transfer](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L210-L404)

**Triple formula.** For $a_0<a_1<a_2$, divide the two adjacent gaps by their gcd to obtain $u,v$, and put $q=u+v$. Set $x=uh,\ y=vh,\ L=x+y,\ s=\{x\},\ t'=\{y\}$. The probability $P$ that the three phases lie in the specified arc is

$$
\frac P{h^3}=1+\frac{1}{xyL}
\begin{cases}
 s t'(1-s-t') & s+t'\le1,\\
 -(1-s)(1-t')(s+t'-1) & s+t'>1 .
\end{cases}                                                     \tag{1}
$$

To prove (1), translate the triple and absorb its common gap factor into the uniform slope. This gives the triple $0,u,q$. Conditional on its endpoint phases lying in $[0,h)$, those phases $U,V_0$ are independent uniform on that interval. Given $U,V_0$, the middle phase is uniform on the $q$ solutions of $qX=vU+uV_0\bmod1$. Indeed the $q$ possible slopes are equally likely and multiplication by $u$ permutes residues modulo $q$. Put $S=vU+uV_0$. The number of solutions in the arc is the number of integers $j$ with $0\le S+j<L$, which is $1+\lfloor S\rfloor+\lfloor L-S\rfloor$ off null boundaries. Since $S$ and $L-S$ have the same law,

$$
P=\frac{h^2}{q}(1+2\mathbb E\lfloor S\rfloor),\qquad
\frac P{h^3}=1+\frac{\mathbb E(1-2\{S\})}{L}.                    \tag{2}
$$

Here $S$ is the sum of independent uniforms on $[0,x]$ and $[0,y]$. In the double integral of $1-2\{z+w\}$, any full unit interval in either variable integrates to zero. On the remaining rectangle $[0,s]\times[0,t']$ the integral of $1-2(z+w)$ is $st'(1-s-t')$. If the rectangle crosses $z+w=1$, twice the area beyond that line adds $(s+t'-1)^2$. This gives (1).

It follows that

$$
\frac{25}{27}h^3\ \le\ P\ \le\ h^3+\frac{h^2}{q}.               \tag{3}
$$

The upper bound follows from (2) and $\mathbb ES=L/2$. For the lower bound the only deficit occurs at $d=s+t'>1$. In its denominator $xyL\ge st'd$, and for fixed $d$ the product $st'\le d^2/4$. Consequently the deficit relative to $h^3$ is at most

$$
\frac{d-1}{d}\left(1-\frac{d-1}{st'}\right)
\ \le\ \frac{(d-1)(2-d)^2}{d^3}
= z(1-2z)^2,\qquad z=(d-1)/d.
$$

For $0\le z\le1/2$, the difference $2/27-z(1-2z)^2=(1-6z)^2(2-3z)/27$ is nonnegative. Equality in the deficit occurs at $x=y=3/5$, realized by $0,1,2$ with $h=3/5$. For extraction take any sequence of Singer moduli $m\to\infty$, $h=1/(2m)$, $u=\lfloor6m/5\rfloor,\ v=u+1$. These gaps are coprime and $uh,vh\to3/5$, so $P/h^3\to25/27$. This sharpness is for a specified triple. For $0,3,7$ at $h=1/6$, (1) recovers $P=13/3024$. [October report's example](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1517-L1539) · [Earlier exact integral for half-width cells](../beyond2/NOTES.md#exact-triple-collision-probability)

## How much triple mass an integer input can supply

Write $T=\mathbb E\binom R3$. Summing (3) gives the diameter-independent bound

$$
\frac{25}{27}\binom n3 h^3\ \le\ T\ \le\
\binom n3 h^3+h^2\sqrt{2\binom n2\binom n3}.                      \tag{4}
$$

For the upper bound fix endpoints $a<c$ containing $k$ intermediate points $b$. Their reduced fractions $(b-a)/(c-a)$ are distinct and have denominators $q$ as in (3). At most $D(D-1)/2$ fractions in $(0,1)$ have denominator at most $D$, by counting possible numerators. Thus the $i$-th smallest denominator exceeds $\sqrt{2i}$. The sum of the $k$ reciprocals is at most $\sqrt{2k}$, by integrating $1/\sqrt{2x}$ from $0$ to $k$. Summing over endpoint pairs and applying Cauchy–Schwarz gives the square root in (4), since $\sum k=\binom n3$. In particular $T=O(\sqrt n)$ uniformly at bounded load $nh$.

## The sharp finite occupation bound from three moments

Let $L_j$ be the least possible $\Pr(Z>0)$ over integer laws on $\{0,\ldots,n\}$ with the same first $j$ moments as $R$. Thus the three-moment certificate is $bL_3$. The comparison grants it the **actual value** of $T$ on the input.

Set $W=\mathbb E[R(n-R)]$. If $W=0$ the two endpoints carry the entire law and $L_2=L_3=\mu/n$. Otherwise put $\xi=\mathbb E[R^2(n-R)]/W$ and choose $1\le k\le n-2$ with $k\le\xi\le k+1$. Then

$$
L_3=\frac{\mu}{n}+\frac{W}{n}
 \left(\frac{k+1-\xi}{k}+\frac{\xi-k}{k+1}\right).               \tag{5}
$$

Indeed, weight the original law at each interior integer $r$ by $r(n-r)/W$ to form a probability law $\pi$ with mean $\xi$. Then $\Pr(R>0)=\mu/n+(W/n)\mathbb E_\pi(1/r)$. By discrete convexity the least expectation of $1/r$ at that mean occurs on $k,k+1$ with masses $k+1-\xi,\xi-k$. To see attainment in the original moments, divide each of these new tilted masses by $r(n-r)/W$. Their contribution to the original mean is $W\mathbb E_\pi[1/(n-r)]$ for the new tilted law. This also decreases weakly by convexity, leaving a nonnegative mass at $n$ to restore the mean. The remaining mass at zero is nonnegative because the new occupation is at most the old one. The mean, $W$ and $W\xi$ recover all three raw moments. This proves (5) with an extremal law supported on $0,k,k+1,n$.

For $(n-1)h\le1$ we may take $k=1$, since

$$
\xi-1=\frac{2(n-2)V-6T}{n(n-1)h(1-h)}
 \le\frac{(n-2)h}{1-h}\le1 .
$$

On this range (5) simplifies to

$$
L_3=L_2+\frac{3T}{n},\qquad L_2=\mu-V.                           \tag{6}
$$

Indeed the cubic $r-\binom r2+(3/n)\binom r3$ agrees with the occupation indicator at $0,1,2,n$, the supporting points in (5). The two-moment minimum is attained on $0,1,2$. In the extremal law for these moments all triple hits occur at $n$, with mass $T/\binom n3$. [Two-moment minimum at all loads](../lower-method/NOTES.md#what-the-two-moments-can-certify)

**All loads and moduli.** For the $k$ of (5), define

$$
P_k(r)=1-\frac{(r-k)(r-k-1)}{k(k+1)},\quad
Q_k(r)=1-\left(1-\frac rn\right)\frac{(r-k)(r-k-1)}{k(k+1)}.
$$

Both minorize $\mathbf1_{r>0}$ on the integer support. The cubic is exact at $0,k,k+1,n$, so $L_3=\mathbb E Q_k(R)$ and $L_2\ge\mathbb E P_k(R)$. Subtracting and dropping the negative quadratic term gives

$$
0\le L_3-L_2\le\frac{\mathbb ER^3}{2n}+\frac{\mu}{n}.
$$

By (4), $\mathbb ER^3=\mu+6V+6T=O(\sqrt n)$ uniformly when $\mu\le4$. To recall the two-moment bound, put $v=(n-1)h,\ j=1+\lfloor v\rfloor$. The accepted formula is $L_2=nh(2j-v)/(j(j+1))$. The identity $32j^3-27v(2j-v)^2=(2j-3v)^2(8j-3v)$, together with $4j\le(j+1)^2$, gives $L_2/\sqrt\mu\le\sqrt{8n/[27(n-1)]}$. Thus for $1/4\le\mu\le4$,

$$
L_3(h)\le\left(\sqrt{8/27}+O(n^{-1/2})\right)\sqrt{nh}.
$$

The same inequality holds outside this range because $L_3\le\min(1,\mu)\le\sqrt\mu/2$ there. A cyclic Sidon template satisfies $b\le\sqrt m+1$ by counting distinct nonzero ordered differences. Hence $bL_3\le\sqrt m\,L_3+1\le(\sqrt{8/27}+O(n^{-1/2}))\sqrt{n\delta}+1$.

It follows that $bL_3\le c_0\sqrt n+O(1)$ over **all** such inputs, widths and moduli, with an absolute implied constant. Primes in fixed relative intervals give Singer moduli $m\sim3n/4$. Taking $\delta=1/2$ and $b\sim\sqrt m$ then gives $L_2\to4/9$ and attains the leading coefficient. At these parameters (4) and (6) give the more precise bound

$$
\limsup_{n\to\infty} b(L_3-L_2)
 \le 3\,\frac{\sqrt3}{2}\,\frac{(2/3)^2}{\sqrt6}
 =\frac{\sqrt2}{3}.
$$

This bounds the gain before integer rounding. The October report gave a sharpness example for three-wise independent affine characters over finite fields. Equations (4)–(6) bound the certificate computed from the true moments of **every integer input in the circle model**. Actual occupation can exceed (5). For $A=\{0,1,2,3\}$, $m=3,\delta=1/2$, the two minima and the actual occupation are $1/2,\ 77/144,\ 29/54$, respectively. [Finite-field obstruction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1541-L1596)

**Unequal arcs.** The same $c_0\sqrt n+O(1)$ ceiling holds for the sum of three-moment bounds over disjoint arcs of lengths $h_1,\ldots,h_s$ whose equal pair sums fix the unordered pair of arc labels. For $s\ge2$ the off-diagonal ordered difference arcs have disjoint interiors by this label property, so $2(s-1)\sum_i h_i\le1$. Applying the last single-arc bound and Cauchy–Schwarz gives

$$
\sum_i L_3(h_i)/\sqrt n\le
 \left(\sqrt{8/27}+O(n^{-1/2})\right)\sqrt{\frac{s}{2(s-1)}}.
$$

For $s>c_0\sqrt n$ the right side is $c_0+O(n^{-1/2})$. For smaller $s$ the sum of occupation probabilities is at most $s$. The equal-width Singer arcs already attain the leading coefficient in this class. [Arc packing in the October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1374-L1440)

## A condition that turns triple hits into Sidon points

Put $F=\mathbb E\binom R4$. For $r>0$, the surplus in the occupation identity is $G(r)=1-r+\binom r2=(3/r)\binom r3$, with $G(0)=0$. Under the law weighted by $\binom r3/T$, the mean cell size is $3+4F/T$. Jensen's inequality for $1/r$ gives

$$
\Pr(R>0)=\mu-V+\mathbb E G(R),\qquad
\mathbb E G(R)\ge\frac{3T^2}{3T+4F}.                               \tag{7}
$$

At the classical parameters (4) gives $\liminf T\ge(25/27)(2/3)^3/6=100/2187$. Any uniform upper bound on $F/T^2$ therefore yields a fixed gain. For example, $F\le T/4$ gives $\mathbb EG(R)\ge3T/4$. Multiplying by $b/\sqrt n\to\sqrt3/2$ gives the coefficient $349\sqrt3/1458$ stated above.

An actual family shows where this sufficient condition stops. For $A=\{0,\ldots,n-1\}$ and $h\sim2/(3n)$ we have $qh\le1$ eventually for every triple, so (1) gives $P=h^2/q$. Group by the primitive denominator $q$ and span $jq$. Each such span has $\varphi(q)$ intermediate positions of reduced denominator $q$. Hence

$$
T=h^2\sum_{q=2}^{n-1}\frac{\varphi(q)}q
      \sum_{1\le j\le(n-1)/q}(n-jq)=O(\log n),
$$

using $\varphi(q)/q\le1$ and the inner bound $n^2/q$. The event $0\le\theta<h/(2n),\ 0\le t<h/2$ puts all $n$ points in the specified arc at zero. Thus $F\ge\binom n4 h^2/(4n)=\Omega(n)$ and the surplus lower bound in (7) tends to zero on intervals. Intervals themselves contain large Singer subsets. A universal gain through triple hits requires finer control of which hits occur in moderately sized cells, or a separate extraction on the inputs with heavy cells. [Interval heavy-cell example](../NOTES.md#2-higher-bonferroni-fails-on-intervals)

## Verification and sources

These are paper proofs with rational computational checks. From the repository root run

~~~sh
python3 -ISB experiments/erdos530/lower-beyond/check.py
~~~

The checker compares (1) against 1,275 independently integrated probabilities, including half-width Singer extraction and widths above $1/2$. It compares (5) against exhaustive rational enumeration of four-atom supports for 147 laws. It also checks the moment bounds against exact circle occupation on four integer inputs, the interval divisor formula at $4\le n\le30$, and the constants in (3), (6) and (7). [Checker](check.py) · [Accepted triple integrator](../beyond2/triples.py) · [Accepted two-moment calculation and circular-gap integrator](../lower-method/check.py)

The earliest proof of $c_0$ found in the supplied literature is the sidon-palomar report dated 3 October 2026, committed 4 October. Park proved the same bound independently. Both have accompanying Lean proofs. Bailleul and Riblet proved the earlier $1/(3\sqrt3)$ lower coefficient. Phal and Gemini proved an upper coefficient strictly below one. The literature comparison used the four supplied offline sources. A broader literature check was unavailable. [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
