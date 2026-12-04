# Sidon subsets from additional affine phases, and an obstruction at low energy

Let $s(A)$ be the largest size of a Sidon subset of a finite set of reals $A$, with doubles included in the pair sums. Write $N=|A|$, $E(A)=\#\{(a,b,c,d)\in A^4:a+b=c+d\}$ and $c_0=2/(3\sqrt3)$. The October 2026 sidon-palomar report and Park's independent November proof give $s(A)\ge(c_0-o(1))\sqrt N$ for every input. The positive-energy theorem improves this by a fixed amount when $E(A)\ge\eta N^3$ for fixed $\eta>0$. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338) · [Positive-energy theorem](../lower-small-doubling/NOTES.md#3-sets-with-large-additive-energy)

At the other end, for each fixed $C>0$ with $E(A)\le CN^{5/2}$, the lower coefficient is at least $\max\{\tfrac34(2/C)^{1/3},\,c_0+1/(9\sqrt3+6C)\}$ up to $o_C(1)$. The report supplies the first term by alteration and the finite fibre-matching step behind the second. Averaging the latter over affine compressions in `differences.md` gives the gain for every fixed $C$. [October report, Proposition 9.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1275-L1335) · [Proposition 10.5](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1890-L1969) · [Comparison and crossover](differences.md#comparing-the-two-energy-bounds)

- **A deterministic gain.** If a map preserving pair-sum equalities splits $A$ into two equally large level sets, then $s(A)\ge(25\sqrt3/108-o(1))\sqrt N$, with $25\sqrt3/108>0.4$. Theorem 1 gives the gain for arbitrary level sizes. If the level sets admit independent phase shifts and the largest has $o(N)$ points, Theorem 2 gives coefficient $\sqrt{2/5}(1-e^{-5/4})>0.45$.
- **An obstruction to the proposed moment argument.** There are explicit inputs with $E(A)/N^3\to0$ and $E(A)/N^{5/2}\to\infty$ on which the usual one-bin count converges in total variation to the predicted Poisson law. Its expected raw fourth Bonferroni lower bound is negative at $m\sim3N/4$. Even optimizing the modulus, retaining any three quarters of the input and choosing any injective integer model gives at most $16N^{7/16}$ from that bound. Theorem 3 covers Park's prime-field compression and a growing range of even orders.
- **A deterministic family beyond the extra-phase criterion.** In §5 the inputs consist of complete periods of the reduced residue classes modulo a squarefree integer. Every real sum-preserving map is affine, with a quantitative version after deletions. Direct extraction using Singer sets gives coefficient $\sqrt{4/5}(1-e^{-5/4})=0.6381695\ldots$ for the full family specified there.

The uniform gain for all inputs with $E(A)\le\eta N^3$ remains open. The proofs below are on paper. The accompanying Python checks finite examples and constants.

## 1. A second affine parameter

Call $f$ sum-preserving on $A$ if $a+b=c+d$ implies $f(a)+f(b)=f(c)+f(d)$. We may give the points of $A$ integer coordinates $x_a$ that preserve and reflect all pair-sum equalities. On their rational span, choose a rational linear functional that is injective on $A\cup(A+A)$, then clear denominators. There are only finitely many proper hyperplanes of forbidden functionals. The same construction on the values of a real sum-preserving map gives integer values $y_a$ with the same level sets and still preserving sums. [Park, §2](https://doi.org/10.5281/zenodo.24528338) · [Bailleul and Riblet, §2](https://arxiv.org/abs/2605.03181)

Fix $m\ge1$, a cyclic Sidon set $S\subseteq\mathbb Z/m\mathbb Z$ of size $b$, and $h=1/(2m)$. The retained windows on the circle are $J_j=j/m+[0,h)$ for $0\le j<m$. If the phases $z_a$ preserve pair-sum equalities modulo one, their window labels preserve the same equalities modulo $m$. Indeed, $mz_a=j_a+e_a$ with $0\le e_a<1/2$ using the representative in $[0,1)$. The difference of two error sums for an equality is an integer in $(-1,1)$, hence zero. Choosing one input from each occupied window indexed by $S$ gives a Sidon subset. Whenever a uniform common shift makes the window laws identical, this gives

$$
s(A)\ \ge\ b\,\Pr(K>0),\qquad K=\#\{a:z_a\in J_0\}.
$$

Circle phases occur in the October report, and Park gives a prime-field version. [October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Torus pair and occupancy identities](../dichotomy/NOTES.md)

**Theorem 1.** Let $n_i$ be the sizes of the level sets of any real sum-preserving map on $A$. For $Nh\le1$,

$$
s(A)\ \ge\ b\left[Nh-\binom N2 h^2
             +\frac{h^3}{2}\sum_i (N-n_i)\binom{n_i}{2}\right]. \tag{1}
$$

*Proof.* Use independent uniform circle variables $\theta,\psi,\phi$ and put $z_a=x_a\theta+y_a\psi+\phi$. Conditional on $\theta$, let $u_i$ be the probability that a uniform translate of the points $x_a\theta$ in level $i$ hits $J_0$. Put $a_i=n_i h$ and $d_i=a_i-u_i$. The union bound gives $0\le d_i\le a_i$. Two distinct points $x,x'$ with one uniform shift $v$ have independent images $x\theta+v,x'\theta+v$ before conditioning on $\theta$. The integer matrix defining the two images has nonzero determinant and maps the uniform measure onto uniform measure on the two-torus. The first two inclusion-exclusion terms within a level therefore give

$$
\mathbb E d_i\le B_i,\qquad B_i=\binom{n_i}{2}h^2.
$$

For two distinct levels $y_i,y_j$, their shifts $y_i\psi+\phi,y_j\psi+\phi$ are likewise independent even conditional on $\theta$. The first two inclusion-exclusion terms for the *level hit events* give $\Pr(K>0\mid\theta)\ge\sum_i u_i-\sum_{i<j}u_i u_j$. In each product,

$$
a_i a_j-u_i u_j=a_i d_j+a_j d_i-d_i d_j
                  \ge (a_i d_j+a_j d_i)/2,
$$

since $d_i d_j$ is at most each of $a_i d_j,a_j d_i$. The resulting coefficient of $-d_i$ is $1-(Nh-a_i)/2\ge0$. Substituting $\mathbb E d_i\le B_i$ and using $\sum_i B_i+\sum_{i<j}a_i a_j=\binom N2h^2$ proves (1).

For any fixed $c>0$, take a prime $p\sim\sqrt{cN}$, $m=p(p-1)$ and Ruzsa's cyclic Sidon set of size $b=p-1$. These choices use the prime number theorem and the construction in Park. With $c=3/4$ and $w_i=n_i/N$, (1) gives, uniformly in the level sizes,

$$
\frac{s(A)}{\sqrt N}\ \ge\ c_0+
      \frac{\sqrt3}{27}\sum_i w_i^2(1-w_i)-o(1). \tag{2}
$$

In particular a single level with mass $w$ bounded away from zero and one gives a fixed gain. For two equal levels the sum is $1/4$ and the coefficient is $25\sqrt3/108$. The strict comparison with $2/5$ follows from $125^2\cdot3>216^2$. [Park, cyclic construction and prime choice](https://doi.org/10.5281/zenodo.24528338)

## 2. Independent shifts of parts

Suppose $A$ is partitioned into parts of sizes $n_i$ such that every pair-sum equality in $A$ uses the same unordered pair of part indices on both sides, with repetitions counted. For instance, this holds for the fibres of a sum-preserving map whose image is Sidon. Every part may now use its own independent uniform shift $\phi_i$, with a common independent uniform slope $\theta$. The phases $z_a=x_a\theta+\phi_i$ preserve sums because the shifts cancel.

**Theorem 2.** For these phases and a specified window, with $\lambda=Nh$,

$$
d_{\mathrm{TV}}\bigl(\mathcal L(K),\operatorname{Pois}(\lambda)\bigr)
     \le h^2\left(2\sum_i n_i^2-N\right). \tag{3}
$$

Here total variation is the supremum of the probability difference over events. In particular (3) controls both the empty-window probability and the probability of at least three points.

*Proof.* Let $Y$ be the number of parts that hit the window. The event $Y\ne K$ requires two points of one part in the window, so $\Pr(Y\ne K)\le\sum_i B_i$ by the pair computation above. Given $\theta$, the hit indicators are independent Bernoulli variables with parameters $u_i$. The total variation between a Bernoulli variable of parameter $u$ and a Poisson variable of mean $u$ is $u(1-e^{-u})\le u^2$ (the positive Bernoulli excess is at one). Couple each pair independently with this mismatch probability. Their sums differ with probability at most $\sum_i u_i^2$. The sum of the independent Poisson variables has mean $U=\sum_i u_i$ and is Poisson. Adding an independent Poisson of mean $\lambda-U$ couples it to $\operatorname{Pois}(\lambda)$ with mismatch probability at most $\lambda-U$. Average these bounds, using $\mathbb E(\lambda-U)\le\sum_i B_i$ and $\sum_i u_i^2\le h^2\sum_i n_i^2$. This proves (3).

If $\max_i n_i=o(N)$ and $m\sim cN$, the right side tends to zero. The one-per-window extraction now gives $\sqrt c(1-e^{-1/(2c)})-o(1)$ on the $\sqrt N$ scale. For $c=2/5$ this is about $0.45125$. This proves the previously computed Poisson prediction on a deterministic class of inputs, with randomness only in the compression. [Earlier occupancy computations and optimization](../beyond2/NOTES.md)

## 3. A uniform obstruction to raw Bonferroni bounds

The October report's Theorem 10.4 constructs sets whose actual occupancy is below the Poisson prediction at $m=25N$. Theorem 3 below concerns the polynomial used to bound occupancy. It applies across moduli, including to examples in §4 where the one-window law does converge to Poisson. [October report, Theorem 10.4](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L1599-L1631)

Write $[L]=\{0,\ldots,L-1\}$. Take $k\ge3$, $L\ge k^3$ and $N=kL$. Suppose an input $A\subset\mathbb Z$ consists of $k$ disjoint arithmetic progressions of length $L$. In a window containing $v$ points the raw even-order lower polynomial is

$$
P_r(v)=\sum_{j=1}^{r}(-1)^{j+1}\binom vj,\qquad
P_r(0)=0,\qquad P_r(v)=1-\binom{v-1}{r}\quad(v\ge1,\ r\ \text{even}).
$$

The last identity follows by Pascal's formula. The proposed lower certificate is the expectation of $\sum_{j\in S}P_r(K_j)$, where $K_j$ counts inputs in the $j$th retained window.

**Theorem 3.** Keep any subset $A'$ of size at least $3N/4$ and take any injective sum-preserving integer map $f$ on $A'$. For every cyclic Sidon template, every modulus, and every even $4\le r\le\lfloor3L/4\rfloor-5$, the positive part of this certificate on $f(A')$ is at most

$$
                      16N^{7/16}. \tag{4}
$$

The bound applies to the one-slope circle compression and to Park's affine prime-field compression at every prime larger than the diameter of $f(A')$. At $m\sim cN$ for every fixed $c>0$, the expected polynomial is eventually negative in each window in the circle model and each nonempty prime-field window. Independent uniform translation of the template is allowed.

*Proof.* Some row retains $t\ge3L/4$ points. Its image has sumset size at most $2L-1$, since $f$ preserves equal input sums. For $L\ge16$ this is at most $3t-4$. The accepted integer $3t-4$ inequality puts this image inside $u+g[0,D]$ with integers $g\ge1$ and $1\le D\le 2L-1-t<2L$, by dividing by the gcd of its differences. This use of the inequality permits arbitrary new equalities in the image. [Normalized diameter bound, Proposition 4′](../lower-small-doubling/NOTES.md)

For a specified circle window $J_j$, the slope $g\theta$ and intercept $u\theta+\phi$ are independent uniform circle variables. If the former is in $[0,h/(2D))$ and the latter is in the first half of $J_j$, the entire row lands in $J_j$. This has probability $h^2/(4D)=1/(16m^2D)$.

In Park's model let $P$ be the prime, let $H=\lfloor P/(2m)\rfloor$ and use the window $\{j+m\ell:0\le\ell<H\}$ in representatives modulo $P$. If $P<2m$, every window is empty. Otherwise the slope $w$ and intercept $z$ of the image row are independent uniform residues, since $g\ne0\bmod P$ and the original affine parameters are uniform, including slope zero. Require $w=ms$ with $0\le s\le\lfloor H/(2D)\rfloor$ and $z=j+m\ell$ with $0\le\ell<\lceil H/2\rceil$. For each row coordinate $0\le a\le D$ we have $\ell+sa<H$, so all its images lie in the specified window without wrapping. The probability is at least $H^2/(4DP^2)\ge1/(64m^2D)$. [Park, occupancy lemma and definition of the windows](https://doi.org/10.5281/zenodo.24528338)

In either model with nonempty windows, $K_j\ge t$ on the event just exhibited. By symmetry and unimodality of binomial coefficients, $\binom{t-1}{r}\ge\binom{t-1}{4}\ge L^4/384$ in the entire stated range ($t-4\ge L/2$). Thus

$$
\mathbb E P_r(K_j)\ \le\ 1-\frac{\binom{t-1}{4}}{64m^2D}
                   \ \le\ 1-\frac{L^3}{49152m^2}. \tag{5}
$$

This is negative for $m\le L^{3/2}/256$, which eventually includes every $m\sim cN$ as $k\to\infty$ because $L^{3/2}/N\ge\sqrt k$. For larger $m$, use $P_r(v)\le\mathbf1_{v>0}\le v$. Each point hits a specified window with probability at most $1/(2m)$. The distinct ordered nonzero differences of a cyclic Sidon template give $b(b-1)\le m-1$ and $b\le2\sqrt m$. Summing over its $b$ windows gives at most $N/\sqrt m\le16N/L^{3/4}\le16N^{7/16}$, since $L\ge N^{3/4}$. This proves (4).

The earlier diameter obstruction uses an event on which the entire input collapses. Here one dense row suffices, even in models of arbitrarily large diameter. The order $r$ may be chosen after the restriction, model and modulus. Window counts capped before averaging and choices of phases based on their realized occupancy remain outside (4). [Earlier Propositions E, E′ and F](../dichotomy/NOTES.md)

## 4. A one-slope Poisson limit with divergent fourth-order error

Set $L=k^3$, $B=N^3$ and take the rows $B^i+[L]$ for $1\le i\le k$. Equality of two input pair sums gives equality of their low digits and equality of the multisets of row indices. There is no base-$B$ carry. The row index set contributes $2k^2-k$ ordered equalities. The interval contributes $e(L)=(2L^3+L)/3$, by squaring its triangular sum multiplicities. Consequently

$$
 E(A)=e(L)(2k^2-k),\qquad
 E(A)/N^3\sim4/(3k),\qquad E(A)/N^{5/2}\sim4k/3.
$$

Even the original single slope has the Poisson limit on this explicit integer input. Couple a uniform $\theta$ and the $k$ shifts $\{B^i\theta\}$ to independent uniform $\Theta,V_1,\ldots,V_k$ as follows. Keep the first base-$B$ digit of each of $\theta,\{B\theta\},\ldots,\{B^k\theta\}$, and fill its tail with fresh independent digits. The retained digits are distinct positions of the expansion of $\theta$, hence independent. Each coordinate moves by at most $1/B$. Use the same independent uniform $\phi$ in both models. For $0\le j<L$, the two phases $j\theta+B^i\theta+\phi$ and $j\Theta+V_i+\phi$ have circle distance at most $L/B$. The chance that a specified window distinguishes them is at most $4L/B$, by the two boundary neighborhoods and the uniform common shift. Conditional on $\phi$, the $V_i+\phi$ are independent uniform shifts. Combining the union bound with (3) gives

$$
 d_{\mathrm{TV}}\bigl(\mathcal L(K),\operatorname{Pois}(Nh)\bigr)
 \le 4NL/B+h^2(2kL^2-N). \tag{6}
$$

At $m\sim cN$ the right side tends to zero. At the same modulus (5) tends to minus infinity for the fourth-order lower polynomial. The rare events in Theorem 3 account for the failure of the Poisson factorial-moment substitution here.

These inputs have at most $(2L-1)(k^2-k+1)$ signed differences. At $m\asymp N$ the accepted colliding-differences estimate bounds the expected number of extra Sidon representatives beyond one per occupied fibre by $O(k)=o(\sqrt N)$. The bound on the number of differences persists under restriction and sum-preserving maps, because equal signed differences give equal cross sums. [Multiple representatives, Lemma 1 and corollary](../NOTES.md)

This particular family actually has $s(A)\ge(1-o(1))\sqrt N$. Replacing $B^i+j$ by $(i-1)L+j$ is a sum-preserving bijection onto $[N]$. For a prime $p\sim\sqrt N$ with $p(p-1)\ge N$, a uniformly translated Ruzsa set meets $[N]$ in mean $N/p$. Each such intersection pulls back to a Sidon set. [Cyclic extraction on integer models](../lower-small-doubling/NOTES.md)

## 5. Reduced residue classes

Let $H>1$ be squarefree with all prime factors at least five, $R=(\mathbb Z/H\mathbb Z)^\times$, $k=|R|$ and $\delta=k/H$. Use representatives of $R$ in $[H]$. Take $L\ge k^3$ and

$$
A=\{r+Hj:r\in R,\ j\in[L]\},\qquad N=Lk .
$$

Let $\delta\to0$, for example by taking all primes from five up to a growing cutoff. The divergence of the Euler product follows already from the divergent harmonic series by expanding the finite products. Theorem 3 applies to these rows.

**Theorem 4.** These sets satisfy $\delta N^3/2\le E(A)\le2\delta N^3$ and $E(A)/N^{5/2}\to\infty$. On every subset of size at least $(1-\varepsilon)N$, every real sum-preserving map agrees with a single affine function of the input on $(1-O(\sqrt\varepsilon))N$ points, uniformly as $\varepsilon\to0$. At $\varepsilon=0$ the agreement is exact.

*Residue counts.* Let $r_R(d)=|\{x:x,x+d\in R\}|$ in the cyclic group. At a prime $p$ the corresponding counts are $p-1$ for $d=0$ and $p-2$ otherwise. The Chinese remainder theorem gives

$$
 \sum_d r_R(d)^2=\frac{k^4}{H}\prod_{p\mid H}\left(1+\frac1{(p-1)^3}\right)
 \le \frac{2k^4}{H}.
$$

The product is at most $\exp(\sum_{n\ge4}n^{-3})<2$. Every residue quadruple has at most $L^3$ lifts to an integer equality in $A$. The lower bound follows from $E(A)\ge N^4/|A+A|$ and $|A+A|\le2LH$. Also $k=\prod(p-1)\ge\sqrt H$, so $\delta\sqrt N\ge k^3/H\to\infty$.

Uniformly in $d,e$, the number of $x$ with $x,x+d,x+d+e\in R$ is at least $H\prod_{p\mid H}(1-3/p)\ge k^3/(32H^2)$. Indeed the ratio $(1-3/p)/(1-1/p)^3$ equals $1-(3p-1)/(p-1)^3$. Its deficit is at most $1/4$ and at most $4/(p-1)^2$. Using $\log(1-x)\ge-2x$ and $\sum_{n\ge4}n^{-2}\le1/3$ gives a product of ratios at least $e^{-8/3}>1/32$.

*From the rows to the cyclic group.* Discard the rows missing more than $L/10$ points, a fraction $\rho\le10\varepsilon$ of all rows. Any two consecutive-height pairs have the same input difference $H$, so the map has the same increment $v$ on them. More generally the increment over $s$ heights depends only on $s$ wherever it exists. For $s+1\le D_0=\lfloor2L/3\rfloor$, some heights $j,j+s,j+s+1$ are present, because at least $L-D_0>3L/10$ starts are in range. Induction gives increment $sv$ for $1\le s\le D_0$. A longer pair of heights $a<b$ has a present intermediate height in $[b-D_0,a+D_0]$, which contains more than $L/10$ integers for $L\ge20$. Thus after subtracting $(v/H)x$ from the map, its value on the retained points of each good row is a constant $g(r)$.

Write $R'$ for the good row residues. The height sumset of any two good rows contains $L-2,L-1,L$, since there are at least $L-1$ full-row representations and at most $2L/10$ can be lost. These three sums absorb either possible carry. Consequently $g$ preserves every modular pair-sum equality on $R'$.

For each difference $d$ of $R'$ let $F(d)=g(x+d)-g(x)$ for any witnessing pair. Modular sum preservation makes this well defined. Put $F=0$ on missing differences. If $x,x+d,x+d+e\in R'$, then $F(d+e)=F(d)+F(e)$. Deleting $\rho k$ residues destroys at most $3\rho k^3$ ordered triples in total. The uniform triple bound shows that the fraction $\tau$ of failing pairs $(d,e)$ in the entire cyclic group is at most $96\rho$.

*Stability of additivity.* For fixed $a$ put $D_a(x)=F(a+x)-F(x)$. For uniform independent $x,y$, apply the additivity test at $(a+x,y-x)$ and $(x,y-x)$. Both pairs are uniform, so $D_a(x)=D_a(y)$ with probability at least $1-2\tau$. This agreement probability is the sum of squared atom masses, so some value $V(a)$ has mass at least $1-2\tau$. When $\tau<1/6$, the identity $D_{a+b}(x)=D_a(x+b)+D_b(x)$ gives $V(a+b)=V(a)+V(b)$, as all three majority values occur together for some $x$. An additive map from a finite group to the reals vanishes. Hence if $F(a)\ne0$ the test at $(a,x)$ fails with probability at least $1-2\tau$. Such differences occupy at most a fraction $\tau/(1-2\tau)$ of the group.

Pairs in $(R')^2$ with unequal $g$-values must use these exceptional differences. Cauchy–Schwarz and the squared difference count bound their number by $k^2\sqrt{2\tau/(1-2\tau)}$. A single $g$-value therefore occurs on at least a fraction $1-u$ of the good rows, where $u=(1-\rho)^{-2}\sqrt{2\tau/(1-2\tau)}$. Restoring the linear term gives affine agreement on at least $(1-\varepsilon-\rho-u)N$ retained points. This also proves exact agreement for zero deletions.

It follows that on any $(1-o(1))N$ restriction either one level has mass $1-o(1)$ or every level has mass $o(1)$, according as the approximating affine function is constant or injective. In both cases the gain term in (2) tends to zero. If all independently shiftable parts had size $o(N)$, combining them into two comparably sized classes would give a sum-preserving indicator with two large level sets, contradicting this conclusion.

**Theorem 5.** For this entire family,

$$
 s(A)\ge\bigl(\sqrt{4/5}(1-e^{-5/4})-o(1)\bigr)\sqrt N .
$$

*Empty intervals among reduced residues.* For a uniform residue $y\bmod H$, let $Z$ count $0\le j<J$ with $y+j\in R$. If $J\delta\to\lambda>0$ and $\delta\to0$, then $\Pr(Z>0)\to1-e^{-\lambda}$. For fixed $t\ge1$ split the primes of $H$ at $w=\lfloor\log J/(8\log4)\rfloor$, and write $H_s,H_\ell$ for the small- and large-prime products, with densities $\delta_s,\delta_\ell$. On each dyadic interval $(u,2u]$ the product of primes divides $\binom{2u}{u}\le4^u$. Rounding $w$ up to a power of two gives $H_s\le4^{2w}\le J^{1/4}$. For any fixed small-prime residue of $y$, $M=J\delta_s+O(H_s)$ offsets survive these primes by periodicity, so $M\sim J\delta_s\to\infty$ uniformly since $\delta_s\ge1/H_s$.

For $t$ distinct surviving offsets $j_1,\ldots,j_t$, the large-prime survival probability is $\prod_{p\mid H_\ell}(1-\nu_p/p)$, where $\nu_p$ counts their distinct residues mod $p$. This is $(1+o_t(1))\delta_\ell^t$ uniformly in the offsets. For $p>w>2t$, subtracting $t\log(1-1/p)$ from the log of the factor costs $O_t(p^{-2})$ if $\nu_p=t$, and at most $O_t(1/p)$ extra otherwise. Exceptional primes divide $D=\prod_{i<j}|j_i-j_j|$, so their reciprocal sum is at most $\log D/(w\log w)=O_t(\log J/(w\log w))=o_t(1)$. The $p^{-2}$ terms sum to $O_t(1/w)$. Conditional on the small-prime residue, summing over the $\binom Mt$ subsets gives $\mathbb E\binom Zt\to\lambda^t/t!$. The upper and lower Bonferroni bounds of fixed odd and even orders now squeeze $\Pr(Z>0)$ to $1-e^{-\lambda}$ by letting those orders grow *after* the limit in $J$. These moments belong to the uniform residue $y$ in this sieve.

*Choosing Singer moduli.* For every $x\to\infty$ we can choose a prime power $Q\sim x$ for which

$$
 \sum_{\substack{r\mid Q^2+Q+1\\ r\ \mathrm{prime},\ r\ge5}}\frac1r=o(1). \tag{7}
$$

Fix a relative width $\beta>0$ and $T=3^a$. Let $y=x^{1/T}$ and choose a prime $p$ in $I=[y,(1+\beta)^{1/T}y]$, of length $\Delta$. Write $Q=p^T$. Each prime $r\ge5$ dividing $Q^2+Q+1$ gives $Q$ order three modulo $r$, so the order of $p$ divides $3T$ and does not divide $T$. It must equal $3T$. In particular $r\equiv1\bmod 3T$, and at most $2T$ residue classes mod $r$ can be roots of the polynomial $X^{2T}+X^T+1$.

The prime number theorem gives $(1+o(1))\Delta/\log y$ choices of $p$ for fixed $T,\beta$. For $r\le y^{1/4}$ each nonzero residue class contains $O(\Delta/(r\log y))$ such primes with an absolute constant, by the sieve estimate proved below. Averaging over $p$, the contribution of these divisors to (7) is at most a constant times $T\sum_{j\ge1}(3Tj+1)^{-2}=O(1/T)$. The larger prime divisors number at most $\log(Q^2+Q+1)/\log(y^{1/4})=O(T)$, each contributing at most $y^{-1/4}$. For any desired reciprocal sum and relative width first fix $\beta$ and take $T$ sufficiently large, then take $x$ sufficiently large. Some $Q\in[x,(1+\beta)x]$ meets both targets, which gives (7).

For the sieve estimate, the terms of a nonzero class in $I$ form a progression of $M=\Delta/r+O(1)$ integers, with step $r$. Set $z=\lfloor M^{1/8}\rfloor$. For squarefree $d\le z$ coprime to $r$ use weights $\lambda_d$ with $\lambda_1=1$. For large $y$ each prime in the progression contributes one to the sum of $(\sum_{d\mid n}\lambda_d)^2$ over its terms $n$. Expanding bounds the prime count by

$$
 M\sum_{d,e}\frac{\lambda_d\lambda_e}{\operatorname{lcm}(d,e)}
       +O\!\left(\Big(\sum_d|\lambda_d|\Big)^2\right),
$$

since the progression meets the multiples of $\operatorname{lcm}(d,e)$ once per period of that length. Write $G=\sum_d 1/\varphi(d)$ over the allowed $d$. Set $u_\ell=\mu(\ell)/(G\varphi(\ell))$ on this same set, where $\mu$ is the Möbius function. Choose $\lambda_d=d\sum_{\ell:\,d\mid\ell}\mu(\ell/d)u_\ell$. Then $\lambda_1=1$, $|\lambda_d|\le d$, and inversion gives $\sum_{d:\,\ell\mid d}\lambda_d/d=u_\ell$. The identity $\gcd(d,e)=\sum_{\ell\mid d,e}\varphi(\ell)$ makes the quadratic form $\sum_\ell\varphi(\ell)u_\ell^2=1/G$. Among the harmonic weights the loss to multiples of $r$ or of a square $j^2$, $j\ge2$, is at most a fraction $1/5+\sum_{j\ge2}j^{-2}\le1/5+3/4$. Since $1/\varphi(d)\ge1/d$, this gives $G\ge (1/20)\sum_{n\le z}1/n$. The count is therefore $O(M/\log z+z^4)=O(M/\log M)$. For fixed $T,\beta$ and all sufficiently large $y$, $\log M\ge(\log y)/2$ uniformly for $r\le y^{1/4}$, giving the asserted absolute constant.

*Direct modular extraction.* Apply (7) at $x=\sqrt{4N/5}$ and put $m=Q^2+Q+1\sim4N/5$. For $g=\gcd(m,H)$ we have $\delta_g=\varphi(g)/g=1-o(1)$ by (7). Remove from $H$ the prime factors of $g$, leaving $H'=H/g$ with density $\delta'=\delta/\delta_g$. For a uniform representative $a\in[m]$, all $J=\lfloor LH/m\rfloor$ integers $a+jm$, $0\le j<J$, lie in $[LH]$. Their coprimality to $H'$ is read by the unit test on $m^{-1}a+j\bmod H'$. By counting representatives, $m^{-1}a\bmod H'$ differs from uniform in total variation by at most $H'/m=o(1)$ since $H\le k^2$. We have $J\delta'\to5/4$. The empty-interval estimate shows that at least a fraction $1-e^{-5/4}-o(1)$ of labels have a survivor. The labels failing coprimality to $g$ cost at most $1-\delta_g=o(1)$, because $g\mid m$. Every remaining survivor belongs to $A$.

Singer's cyclic Sidon set has $Q+1\sim\sqrt m$ elements at this modulus. Some translate meets the occupied labels in at least their density times $Q+1$. Choosing one input per label gives Theorem 5. [Bailleul and Riblet, Singer's lemma for prime powers](https://arxiv.org/abs/2605.03181)

## Reproduction and scope

A sufficient remaining estimate for a uniform improvement is $\Pr(K>0)\ge4/9+\gamma$ at a template modulus $m\sim3N/4$, for some fixed $\gamma>0$ on the low-energy inputs. Theorem 3 limits the raw polynomial approach to this probability. Theorem 5 uses the distribution of reduced residues to bypass it for periodic inputs. An estimate covering arbitrary sets in the intervening energy range is still missing.

From the repository root run

~~~sh
python3 -B experiments/erdos530/lower-low-energy/check.py
~~~

The checker integrates six circle laws exactly and verifies the extracted Sidon sets in all $29^3+43^3$ finite-field maps tested. In a $65$-point restriction it gives occupied probability $128583/259081$ and fourth-order lower polynomial $-3048331/259081$. At $k=65536$ it checks (5) gives at most $-37/27$ per window while (6) gives total variation below $1/50000$. It counts the surviving triples for every pair of shifts at periods $35$ and $385$, certifies ranks for finite sum-preserving maps, verifies the sieve quadratic forms with rationals, and tests every translate of a $17$-point Sidon template mod $273$.

The October report, Park and Bailleul–Riblet supply the lower-bound context. Phal and Gemini give an interval-percolation upper bound for the same extremal function. A broader literature and priority check was unavailable, including for the reduced-residue spacing and sieve arguments. [Park](https://doi.org/10.5281/zenodo.24528338) · [Bailleul and Riblet](https://arxiv.org/abs/2605.03181) · [Phal and Gemini, Theorem 1](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
