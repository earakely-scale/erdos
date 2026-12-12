# What a fixed number of affine-cell moments can certify

For every fixed $d\ge2$, the first $d$ exact moments of one affine cell on an integer interval give the same asymptotic occupation bound as the first two. At the classical scale the moment minimum tends to $4/9$, while the true occupation tends to $2/3-4/(3\pi^2)=0.53157\ldots$. Consequently the best universal Sidon coefficient certified by these moments is exactly $2/(3\sqrt3)$, even if the input determines the modulus and the retention width.

The accepted three-moment theorem bounds the additional certificate on every integer input. For higher orders a single family suffices for a universal obstruction. Intervals have a cell-size distribution with a finite second moment and an infinite third moment in the limit. This forces every limiting polynomial occupation bound of fixed degree to be at most quadratic. The same obstruction holds on arbitrary positive-density subsets of intervals in their given coordinates. The proofs below are on paper, with exact rational checks of the finite formulas. [Accepted three-moment theorem](../lower-beyond/NOTES.md) · [Two-moment optimum](../lower-method/NOTES.md#what-the-two-moments-can-certify)

## The occupation minimum

For a finite $A\subset\mathbb Z$ of size $n$, take independent uniform $\theta,t\in\mathbb R/\mathbb Z$ and set

$$
 R_A=\#\{a\in A:\{a\theta+t\}<h\},\qquad 0<h\le1 .
$$

Every two distinct phases are independent uniform. Indeed, the first phase is uniform independently of $\theta$, and their difference is a nonzero integer times $\theta$. Thus $\mathbb ER_A=nh$ and $\mathbb E[R_A(R_A-1)]=n(n-1)h^2$. Let $L_d(A,h)$ be the minimum of $\Pr(Z>0)$ over laws on $\{0,\ldots,n\}$ with $\mathbb E Z^j=\mathbb E R_A^j$ for $1\le j\le d$. This grants the certificate all the actual moments through degree $d$ and the integer support.

**Theorem.** Write $I_N=\{0,\ldots,N-1\}$. Fix $d\ge2$ and $\alpha>0$. For every sequence $A\subseteq I_N$ with $n=|A|\ge\alpha N$, $n\to\infty$ and $nh\to\lambda\in(0,\infty)$,

$$
 L_d(A,h)\longrightarrow
 f(\lambda)=\frac{\lambda(2k-\lambda)}{k(k+1)},\qquad k=1+\lfloor\lambda\rfloor .       \tag{1}
$$

In particular (1) holds on the full interval for every positive limiting load, including integer loads. The two adjacent formulas agree at a layer boundary.

## Counting primitive lattice segments

For the full interval write $R=R_{I_N}$ and $B_s=\mathbb E(R-s)_+$, where $x_+=\max(x,0)$. For integers $s\ge1$ we have

$$
 B_s=\frac{h^2}{s}\sum_{1\le q\le(N-1)/s}(N-sq)\frac{\varphi(q)}q                  \tag{2}
$$

whenever $(N-1)h\le1$ or $s+1>2(N-1)h+2$. Here $\varphi(1)=1$.

To prove (2), lift a hit at $j$ to $(j,\lfloor j\theta+t\rfloor)$ in the integer lattice, taking representatives of $\theta,t$ in $[0,1)$. The allowable points lie in a convex parallelogram of area $(N-1)h$. If $(N-1)h\le1$, every three hits are collinear. Indeed, after the area-preserving change of vertical coordinate to $y=j\theta+t-\lfloor j\theta+t\rfloor$, the absolute determinant of a triple is its horizontal span times the distance of the middle height from the linear interpolation of the endpoint heights. It is strictly below $(N-1)h$ for three distinct indices and is an integer before the change of coordinates.

At larger widths, $r$ noncollinear lattice points have hull area at least $(r-2)/2$. Triangulate the hull with all the given points as vertices. Starting with the extreme points, each additional point on an edge or in a face increases the number of triangles by at least one. The resulting at least $r-2$ triangles have area at least $1/2$ each. Thus under the second condition of (2), any cell with $r>s$ has collinear hits as well.

On a line, all lattice points between two hits belong to the same cell by convexity and the use of the full integer interval. The $r$ hits are consecutive primitive lattice steps. There are $r-s$ pairs $s$ steps apart when $r>s$. Conversely, a pair whose displacement is $s$ times a primitive vector forces at least $s+1$ hits, so smaller cells contribute zero even when their points are noncollinear.

Consider endpoints $i,i+D$ with $D=sq$. Conditional on endpoint phases $u,v$, the winding $w=\lfloor(i+D)\theta+t\rfloor-\lfloor i\theta+t\rfloor$ is uniform modulo $D$. The $D$ equally likely slopes solve $D\theta=v-u+w$ and give each residue once. Both endpoints hit with probability $h^2$. Exactly $\varphi(q)$ residues $w\bmod D$ have $\gcd(D,w)=s$. There are $N-sq$ choices of the left endpoint. Summing gives (2), including the cases where the cell or a phase crosses the circle origin.

Put $\Lambda=Nh$ and let $\zeta(u)=\sum_{j\ge1}j^{-u}$ for $u>1$. The mean of $\varphi(q)/q$ up to $x$ is $1/\zeta(2)+O(\log(2x)/x)$ for $x\ge1$. Indeed, $\varphi(q)/q=\sum_{a\mid q}\mu(a)/a$ by inclusion-exclusion. Summing the floors $\lfloor x/a\rfloor$ gives $x\sum_{a\ge1}\mu(a)/a^2+O(\log(2x))$. The absolutely convergent product with $\zeta(2)$ gives $\sum_a\mu(a)/a^2=1/\zeta(2)$. Integrating the summatory formula to $N/s$ gives, throughout the range of (2) with $s\le N$,

$$
 B_s=\frac{\Lambda^2}{2\zeta(2)s^2}
       +O\!\left(\frac{\Lambda^2}{Ns}\log(2N/s)\right),\qquad
 B_s\le\frac{\Lambda^2}{s^2}.                                                       \tag{3}
$$

The inequality follows directly from (2) and $\varphi(q)/q\le1$. For bounded $\Lambda$ it implies $\Pr(R\ge r)=O(r^{-3})$ uniformly in $N$, using $s=\lfloor r/2\rfloor$ and $\Pr(R\ge r)\le B_s/(r-s)$ for all sufficiently large $r$. In particular $\mathbb E[R^2\mathbf1_{R>K}]=O(1/K)$ by summing the tail.

At the classical load $Nh\to2/3$, equation (2) applies even at $s=1$. Since $\Pr(R>0)=Nh-B_1$, the true occupation tends to $2/3-2/(9\zeta(2))$. The identity $\zeta(2)=\pi^2/6$ gives the value in the opening paragraph. [Basel identity in the pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/ZetaValues.lean#L452)

## Why the higher moments lose their effect

We first establish two properties of any subsequential limiting law. The bound on $\mathbb ER_A$ gives tightness. Along a further subsequence the probability of each integer converges, defining a random variable $X$ with these limiting probabilities. Since $R_A\le R_{I_N}$ in the same phases and $Nh\le nh/\alpha$ is bounded, (3) gives uniform integrability of $R_A^2$. Consequently

$$
 \mathbb EX=\lambda,\qquad \mathbb E[X(X-1)]=\lambda^2.                              \tag{4}
$$

On a full interval, (3) gives $\mathbb E(X-s)_+=\lambda^2/(2\zeta(2)s^2)$ at every sufficiently large fixed integer $s$. Holes preserve a positive multiple of this lower tail estimate. To see this, translate $A$ by an integer $u$ chosen uniformly from $-(N-1),\ldots,N-1$. Each $j\in I_N$ lies in $A+u$ with probability $\beta=n/(2N-1)$. For fixed phases the expected number of hits of $(A+u)\cap I_N$ over $u$ is exactly $\beta R_{I_N}$. Translation of the full $A$ preserves its count law, as $t+u\theta$ is uniform conditional on $\theta$. Monotonicity and convexity of $x\mapsto(x-s)_+$ give

$$
 \mathbb E(R_A-s)_+\ \ge\ \mathbb E(\beta R_{I_N}-s)_+
 \ \ge\ \frac{\alpha}{2}\,B_{\lceil 2s/\alpha\rceil}.                                \tag{5}
$$

For large fixed $s$, (3), $Nh\ge nh\to\lambda$ and uniform integrability give $\mathbb E(X-s)_+\gg_{\alpha,\lambda}s^{-2}$. For every nonnegative integer $r$,
$\binom r3=\sum_{s=1}^{r-1}(s-1)(r-s)$. Summing the nonnegative terms now gives

$$
 \mathbb E\binom X3=\infty .                                                          \tag{6}
$$

In particular $X$ has infinite support. The divergence is a property of the limiting law itself.

**Moment duality.** Let $J(r)=\mathbf1_{r>0}$. A polynomial $P$ of degree at most $d$ with $P(r)\le J(r)$ at $r=0,\ldots,n$ gives the lower bound $\mathbb EP(R_A)$ on $L_d(A,h)$. Conversely, such polynomials approach the minimum arbitrarily closely. For a short proof, put $v(r)=(r,\ldots,r^d)$ and $m=\mathbb Ev(R_A)$. Take the convex hull of the finitely many points $(v(r),J(r))$ and add the upward vertical ray. The resulting closed convex set contains $(m,L_d)$, while $(m,L_d-\epsilon)$ lies strictly outside. Strict separation gives a linear functional $(b,a)$ smaller at the outside point than everywhere on the set. Its last coefficient satisfies $a>0$ by comparison at $(m,L_d)$. Thus $P(r)=L_d-\epsilon+b\cdot(m-v(r))/a$ lies below $J(r)$ on the support and has expectation $L_d-\epsilon$.

Choose a subsequence attaining $\limsup L_d$ and extract a limiting law $X$ as above. Choose the minorants $P_n$ with $\epsilon=1/n$. The nonnegative slack $J(R_A)-P_n(R_A)$ has expectation at most $1+1/n$. At any $d+1$ fixed integers in the support of $X$, the atom probabilities stay bounded below for large $n$. The slack and hence the value of $P_n$ at each of these integers stay bounded. Inverting the fixed Vandermonde matrix bounds all coefficients. Pass to coefficientwise convergence $P_n\to P$. Then $P(r)\le J(r)$ for every nonnegative integer $r$.

Fatou's lemma, applied to the sum of the nonnegative atom probabilities times the slack, gives

$$
 \mathbb E[J(X)-P(X)]\le\liminf\mathbb E[J(R_A)-P_n(R_A)]\le 1.                     \tag{7}
$$

A polynomial of degree at least three bounded above on the nonnegative integers has negative leading coefficient. Its slack grows at least as a positive multiple of $r^3$, contradicting (6) and (7). Thus $\deg P\le2$, with the zero polynomial allowed. Also $\mathbb E J(R_A)\to\mathbb E J(X)$ by convergence of the mass at zero. Rearranging (7) yields $\limsup L_d\le\mathbb E P(X)$.

To finish, the quadratic $Q(r)=[2kr-r(r-1)]/[k(k+1)]$ minorizes $J$ on the nonnegative integers. For $r\ge1$ its slack is $(r-k)(r-k-1)/[k(k+1)]$. Equations (4) give $\mathbb E Q(X)=f(\lambda)$. Put masses $\lambda(k-\lambda)/k$ and $\lambda(\lambda-k+1)/(k+1)$ at $k$ and $k+1$, respectively, and the remaining mass at zero. The first two masses are nonnegative and sum to $f(\lambda)\le\mathbb E J(X)\le1$. This law $Y$ satisfies (4). Hence $\mathbb E P(X)=\mathbb E P(Y)\le\Pr(Y>0)=f(\lambda)$. Using $Q$ directly at finite $n$ gives $\liminf L_d\ge f(\lambda)$ from the first two actual moments. This proves (1).

## The Sidon coefficient across all scales

Take a cyclic Sidon template of size $b$ modulo $m$, where Sidon means that all unordered pair sums, including doubles, are distinct. Use the arcs $[j/m,(j+\delta)/m)$ for $0<\delta\le1/2$. An equality of retained pair sums gives equal sums of integer labels modulo $m$, since the difference of the two sums of rounding errors has absolute value less than one. Taking one point per occupied template label therefore gives a Sidon set. A uniform template translate has expected size $b\Pr(R_A>0)$ after this selection. The certificate under study replaces the occupation by $L_d(A,\delta/m)$. [October report, affine compression and Singer extraction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L210-L386)

Distinct nonzero ordered differences imply $b\le1+\sqrt m$. With $\lambda_n=n\delta/m$ the normalized certificate is bounded by

$$
 \frac{b L_d}{\sqrt n}\le\frac1{\sqrt n}+
       \sqrt{\frac{\delta}{\lambda_n}}\,\min(1,\lambda_n).
$$

This tends to zero when $\lambda_n\to0$ or $\lambda_n\to\infty$. At a finite positive limiting load on the interval, (1) bounds the limiting upper coefficient by $f(\lambda)/\sqrt{2\lambda}$. On $k-1\le\lambda\le k$ one has

$$
 32k^3-27\lambda(2k-\lambda)^2=(2k-3\lambda)^2(8k-3\lambda)\ge0,\qquad
 \frac{f(\lambda)^2}{2\lambda}\le\frac{16k}{27(k+1)^2}\le\frac4{27}.
$$

Every sequence of input-dependent parameters is covered by these subsequence bounds. An injective, sum-preserving integer model of the full interval is itself an arithmetic progression, since adjacent midpoint equalities force a common step. Its cell law is unchanged by uniformity of the slope and shift. Conversely, primes in relative intervals give Singer moduli $m=q^2+q+1\sim3n/4$ with $b=q+1\sim\sqrt{3n}/2$. At $\delta=1/2$ the two-moment quadratic gives $4/9-o(1)$ on every $n$-point input in an injective, sum-preserving integer model. Thus the optimal universal coefficient from fixed-order moments is $c_0=2/(3\sqrt3)$. On the interval at these very parameters the true occupation gives coefficient $(1-2/\pi^2)/\sqrt3=0.4603\ldots$. A universal improvement of $c_0$ remains open. [Real transfer and interval construction](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L179-L208) · [Accepted all-load optimization](../lower-method/NOTES.md#what-the-two-moments-can-certify)

The same ceiling holds when separate moment bounds are summed over unequal label arcs. Indeed, the preceding optimization gives $\sup_{0<h\le1} L_d(I_n,h)/\sqrt{nh}\to\sqrt{8/27}$, using $L_d\le\min(1,nh)$ at the two extreme loads. If $s\ge2$ disjoint arcs of lengths $h_i$ force an equal circle pair sum to have the same unordered pair of labels, their off-diagonal ordered difference arcs have disjoint interiors. Thus $2(s-1)\sum_i h_i\le1$. By Cauchy–Schwarz, $\sum_i L_d(I_n,h_i)/\sqrt n\le(\sqrt{8/27}+o(1))\sqrt{s/[2(s-1)]}$. This gives $c_0$ when $s\to\infty$, and bounded $s$ contributes $o(\sqrt n)$ points. [October report, arc packing](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L1374-L1440)

**Restrictions and middle energy.** Even allowing the certificate to choose $A\subseteq I_N$ in its original coordinates gives at most $(c_0+o(1))\sqrt N$. If $|A|=o(N)$ the elementary bound above is $O(\sqrt{|A|}+1)$ before normalization. Otherwise pass to a subsequence of positive density and apply (1).

This also gives a middle-energy example for the method. Use the accepted rows $A_{k,L}=\{2L\,2^i+j:0\le i<k,\ 0\le j<L\}$, with $N=kL$. For each fixed $k$ their containing interval has length at most $(2^k+1)L$. Every restriction of size at least $\eta N$ has positive density in that interval for fixed $k,\eta>0$. Thus, as $L\to\infty$ for fixed $k\ge2$, even after optimizing over restrictions, moduli and widths, the degree-$k$ certificate is at most $(c_0+o_k(1))\sqrt N$. Choose $L=L(k)\ge k^3$ large enough for this normalized upper bound to be $c_0+1/k$. This single diagonal sequence has the same ceiling for each fixed degree, by monotonicity in the number of moments. The full input attains $c_0-o(1)$ by the pair bound.

The row energy counting ordered equal sums is $(2k^2-k)(2L^3+L)/3$, and $|A_{k,L}-A_{k,L}|=O(k^2L)$. Thus $E/N^{5/2}\to\infty$, $E/N^3\to0$ and $|A-A|/N^{3/2}\to0$. For every fixed $K$, only $o(N^2)$ pairs have a difference with at most $K\sqrt N$ representations. The actual largest Sidon subset of these rows has size $(1+o(1))\sqrt N$ by their accepted row model. The diagonal choice controls affine-cell moments in the displayed coordinates. It supplies a test family for the middle-energy implication, which concerns all extraction methods. [Binary-row energy and differences](../lower-synthesis/NOTES.md#which-examples-enter-x_n) · [Row Sidon asymptotic, Theorem 1](../lower-middle-energy/NOTES.md#1-the-extremal-size-on-the-specified-family)

## The size of the fourth-moment correction

On $I_n$ with $\lambda_n=nh\to2/3$, the additional occupation certified by the fourth and third moments together satisfies

$$
 L_4(I_n,h)-L_2(I_n,h)
 \ \sim\ \frac{\zeta(3)}{\zeta(2)^3}\frac{(\log n)^2}{n}.                            \tag{8}
$$

Write $V=\mathbb E\binom R2$, $T=\mathbb E\binom R3$, $F=\mathbb E\binom R4$. In this regime $L_2=\lambda_n-V$ eventually, by the accepted finite two-moment formula. The identity $J(r)-r+\binom r2=(3/r)\binom r3$ for $r\ge1$ shows that the occupation surplus of any feasible law is $3T$ times the expectation of $1/r$ under its $\binom r3$-weighted law. This weighted law has mean $\xi=3+4F/T$. Let $j=\lfloor\xi\rfloor$. By discrete convexity the least possible expectation of $1/r$ at this mean is $(j+1-\xi)/j+(\xi-j)/(j+1)$, with weights $j+1-\xi,\xi-j$ on $j,j+1$. [Accepted fourth-moment inequality](../lower-beyond/NOTES.md#a-condition-that-turns-triple-hits-into-sidon-points)

For $l\ge2$, summing the binomial recurrence twice gives $\mathbb E\binom Rl=\sum_{s=1}^{n-1}\binom{s-1}{l-2} B_s$. For $l=3$, (3) gives $T=\lambda_n^2\log n/(2\zeta(2))+O(1)$, since $\sum_{s<n}\log(2n/s)=O(n)$. For $l=4$, insert (2) and sum first over $s$ to get

$$
 \frac{F}{n\lambda_n^2}=\sum_{q<n}\frac{\varphi(q)}q
       \frac1{n^3}\sum_{1\le s<n/q}\frac{\binom{s-1}2}{s}(n-sq)
 \ \longrightarrow\ \frac1{12}\sum_{q\ge1}\frac{\varphi(q)}{q^3}
 =\frac{\zeta(2)}{12\zeta(3)} .
$$

For fixed $q$ the inner normalized sum tends to $\frac12\int_0^{1/q}x(1-qx)\,dx=1/(12q^2)$ and is $O(1/q^2)$ uniformly. The last series follows from the divisor identity for $\varphi(q)/q$ used in (3).

Thus $j\asymp n/\log n$ and $3\le j< n$ eventually. Put masses $T(j+1-\xi)/\binom j3$ and $T(\xi-j)/\binom{j+1}3$ at $j,j+1$. They realize $T$ and $F$ and use at most $3T/(j-2)=o(1)$ of the pair moment. Their contributions to the total mass and mean also tend to zero. Fill in the remaining pair moment at $2$, then the remaining mean at $1$, then the remaining mass at $0$. The masses at $2,1,0$ tend to $2/9,2/9,5/9$, respectively, so this is a feasible law attaining the discrete convexity bound. The surplus is asymptotic to $3T/\xi\sim3T^2/(4F)$. Substitution of the two moment asymptotics proves (8).

## Verification and sources

Run the exact checker from the repository root.

~~~sh
python3 -ISB experiments/erdos530/lower-fixed-moments/check.py
~~~

It integrates over both circle parameters by partitioning slopes where translation endpoints change order. On each open slope interval, every translation gap is affine, so midpoint integration is exact. The full distributions check 291 instances of (2). The checker certifies 157 moment minima by matching a nonnegative atomic law with a polynomial minorant. It compares degrees two and three against the accepted formulas and checks 36 instances of the dense-subset bound (5). At $h=2/(3n)$ two comparisons are given below. The second row gives floors after multiplication by $10^5$. [Checker](check.py) · [Accepted exact circle-gap integrator](../beyond2/triples.py) · [Accepted three-moment minimum](../lower-beyond/check.py)

| Interval size | Two-moment minimum | Four-moment minimum | True occupation |
|---|---:|---:|---:|
| $8$, exact | $17/36$ | $1327/2520$ | $1343/2520$ |
| $2048$, scaled floors | $44455$ | $44966$ | $53157$ |

The earliest proof of $c_0$ found in the supplied literature is the sidon-palomar report dated 3 October 2026. Park gave an independent proof with finite-field affine sampling, also formalized in Lean. Bailleul and Riblet obtained the earlier $1/(3\sqrt3)$ coefficient by compression and Singer covering. Phal and Gemini proved an upper coefficient below one. The literature and priority comparison used these four offline sources. A broader check was unavailable. [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
