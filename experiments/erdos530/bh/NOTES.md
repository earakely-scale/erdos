# Explicit constants for large $B_h$ subsets

A set in an additive group is $B_h$ when its sums of exactly $h$ terms,
with repetitions allowed, distinguish all multisets of size $h$.
Let $\ell_h(N)$ be the minimum, over real sets of size $N$, of the size
of a largest $B_h$ subset. The results below are paper proofs. The
companion checker verifies finite examples with exact arithmetic.
The argument extends the occupancy estimate in Park’s proof of Erdős
#530 and the balanced-equation compression of Bailleul and Riblet.
The October 2026 sidon-palomar report and Park's independent November proof give the coefficient for $h=2$.
Proposition 5.2 of the report also gives the compression factor in (1) for general $h$.
The calculation below applies Bose–Chowla extraction to that estimate and optimizes the coefficient.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) · [Proposition 5.2](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L444-L468) · [Park’s release](https://github.com/eddiepark92-spec/erdos-530-sidon-lean/releases/tag/v1.0),
[Bailleul–Riblet, §3.2](https://arxiv.org/html/2605.03181v1#S3.SS2).

**Theorem.** For each fixed integer $h\ge 2$,
$$
\liminf_{N\to\infty}\frac{\ell_h(N)}{N^{1/h}}
\ge c_h
=\frac{1}{2h-1}
  \left(\frac{2h(h-1)}{2h-1}\right)^{(h-1)/h}.
$$

| $h$ | Optimal limiting ratio of modulus to $N$ | $c_h$ |
|---:|---:|---:|
| 2 | $3/4$ | $2/(3\sqrt{3})\approx 0.384900179$ |
| 3 | $5/12$ | $0.358512380$ |
| 4 | $7/24$ | $0.359945594$ |
| 5 | $9/40$ | $0.366447258$ |

## Compression of integer sets

**Lemma.** Let $A\subset\mathbb Z$ be finite, $m\ge1$ be an integer,
and $\theta,\eta$ be independent uniform variables on $[0,1)$.
Set $w=1/h$, $x_a=am\theta+\eta$, and
$$
B=\{a\in A:\{x_a\}<w\},\qquad
\phi(a)=\lfloor x_a\rfloor\bmod m.
$$
Then $\phi$ preserves equalities of $h$-term sums on $B$, and
$$
\Pr(a\in B)=w,\qquad
\Pr(a,b\in B,\ \phi(a)=\phi(b))=\frac{w^2}{m}\quad(a\ne b).
$$

**Proof.** Equality of two sums of $h$ terms in $A$ gives equality of
the two sums of their $x$-values, since both receive the same phase
$h\eta$. On $B$ the two sums of fractional parts lie in $[0,1)$, and
their difference is an integer by equality of the sums of $x$-values.
The difference vanishes. The two sums of floors agree and therefore
also agree modulo $m$.

For fixed $\theta$, the uniform phase makes $\{x_a\}$ uniform on
$[0,1)$, giving the retention probability. For the pair probability,
let $v=\{x_b\}$ and write $x_a-x_b=mk+e$ with $k\in\mathbb Z$ and
$e\in[-m/2,m/2)$. The quantity $(a-b)m\theta$ traverses $|a-b|$
whole periods modulo $m$, so $e$ is uniform on that interval. The
conditional distribution of $v$ is uniform for every $\theta$, making
$v$ and $e$ independent.

Under a collision the fractional-part difference is congruent to $e$
modulo $m$. It lies in $(-w,w)\subseteq[-m/2,m/2)$, so it equals $e$.
Conversely, if $v$ and $v+e$ lie in $[0,w)$, then
$x_a=\lfloor x_b\rfloor+mk+v+e$, giving retention and equal labels.
For fixed $e$, the allowed interval for $v$ has length
$\max(w-|e|,0)$. Its integral against the uniform density $1/m$ is
$$
\frac1m\int_{-w}^{w}(w-|e|)\,de=\frac{w^2}{m}.
$$

## Extraction and Bose–Chowla construction

**Lemma.** If $S\subseteq\mathbb Z/m\mathbb Z$ is $B_h$, every
$N$-element set of integers contains a $B_h$ subset of size at least
$$
\frac{|S|}{m}\left(\frac Nh-\frac{N(N-1)}{2h^2m}\right).
\tag{1}
$$

**Proof.** Choose an independent uniform translate $t+S$ and take one
element per nonempty fibre whose label belongs to $t+S$. For any
equality of $h$-term sums of the chosen elements, preservation of sum
equalities gives an equality in $t+S$. Subtract $ht$ from both sums
and use the $B_h$ property in $S$ to equate the label multisets.
The labels are injective on the chosen elements, so the original
multisets agree.

If $N_s$ is the size of the retained fibre over $s$, then
$\mathbf{1}_{N_s>0}\ge N_s-\binom{N_s}{2}$ for every nonnegative integer
$N_s$. Each label belongs to the translate with probability $|S|/m$.
The sum of the $N_s$ has expectation $N/h$. The sum of the
$\binom{N_s}{2}$ counts unordered colliding pairs and has expectation
$\binom N2/(h^2m)$. Averaging proves (1), since at least one outcome
attains the lower bound on the expectation.

**Bose–Chowla theorem.** For every prime power $q$ and $h\ge2$ there
is a $B_h$ subset of size $q$ in $\mathbb Z/(q^h-1)\mathbb Z$.

**Proof.** Choose a generator $\gamma$ of $\mathbb F_{q^h}^{\times}$.
Its minimal polynomial over $\mathbb F_q$ has degree $h$, because it
generates the whole field over $\mathbb F_q$ (its powers already
include every nonzero element). In particular $\gamma\notin\mathbb F_q$.
The $q$ nonzero elements $\gamma+a$ for $a\in\mathbb F_q$ are distinct.
Take their discrete logarithms to base $\gamma$ as labels modulo
$q^h-1$. An equality of $h$-term label sums yields
$\prod_{i=1}^h(\gamma+a_i)=\prod_{i=1}^h(\gamma+b_i)$.
The difference of the two monic product polynomials has degree at
most $h-1$ and vanishes at $\gamma$, so it is identically zero.
Unique factorization over $\mathbb F_q$ gives equality of the
multisets of the $a_i$ and $b_i$, including multiplicities.
[Bose and Chowla, Theorems in the additive theory of numbers](https://www.cs.umd.edu/~gasarch/COURSES/858/S13/BoseChowla.pdf).

## Optimizing the bound

Write $\alpha=(h-1)/h$. For any $r>0$, choose primes
$q\sim(rN)^{1/h}$. Indeed, for fixed $\varepsilon>0$ the prime number
theorem gives
$\pi((1+\varepsilon)X)-\pi(X)\sim\varepsilon X/\log X$.
Thus the least prime at least $X$ has ratio to $X$ tending to one.
With $m=q^h-1$ we have $m/N\to r$ and $q/m^{1/h}\to1$. Dividing (1)
by $N^{1/h}$ gives the limiting coefficient
$$
g(r)=r^{-\alpha}\left(\frac1h-\frac{1}{2h^2r}\right).
$$
The derivative is
$$
g'(r)=r^{-\alpha-2}
\left(\frac{\alpha+1}{2h^2}-\frac{\alpha r}{h}\right).
$$
It changes sign from positive to negative at
$r_*=(\alpha+1)/(2h\alpha)=(2h-1)/(2h(h-1))$.
At $r_*$ the parenthesis in $g(r_*)$ becomes
$1/(h(\alpha+1))=1/(2h-1)$. This gives $c_h$. The finite bound
depends on $N,h,q$ alone, so the error after division by $N^{1/h}$
is uniform over input sets.

## Transfer to the reals

**Lemma.** Every finite real set admits an injective map into
$\mathbb Z$ preserving equalities of $h$-term sums.

**Proof.** For $A=\{a_1,\ldots,a_N\}$ with $N\ge2$ let
$\Delta=\min_{i\ne j}|a_i-a_j|>0$. Choose an integer
$M>\max(2h,2/\Delta)$. Among the $M^N+1$ vectors of fractional parts
$(\{ka_i\})_{i=1}^N$, for $k=0,\ldots,M^N$, two occupy the same
half-open cube in the partition of $[0,1)^N$ into $M^N$ cubes of side
$1/M$. Subtract them in order of decreasing $k$. This yields
an integer $d\ge1$ and integers $z_i$ with $|da_i-z_i|<1/M$.
For $i\ne j$, $d|a_i-a_j|\ge\Delta>2/M$, so $z_i\ne z_j$.
Any equality of $h$-term sums in $A$ gives a difference of the
corresponding $z_i$-sums that is an integer of absolute value less
than $2h/M<1$, and hence zero. A set with at most one point
admits such a map directly.

Apply the integer bound to the image. An equality of sums in the
preimage of an integer $B_h$ subset yields identical image
multisets, and injectivity gives identical preimage multisets.
This proves the theorem for real sets.

## Comparison with earlier bounds

Komlós–Sulyok–Szemerédi's comparison theorem gives the order
$N^{1/h}$, as recorded for additive $B_h$ subsets by Jing–Mudgal.
Jing–Mudgal give this comparison with an implicit constant.
Their stronger sum-product result takes a maximum over additive
and multiplicative subsets and allows bounded multiplicity.
[Bailleul–Riblet, §3.2](https://arxiv.org/html/2605.03181v1#S3.SS2)
give the balanced-equation compression with threshold $1/h$ and
describe the cyclic construction needed for the extraction step.
I found no published numerical asymptotic constant for the same
arbitrary-set $B_h$ problem at $h\ge3$ in the accessible papers.
The original KSS article was unavailable through its DOI, so the
comparison here uses the qualitative bound reported by Jing–Mudgal.
[Komlós–Sulyok–Szemerédi](https://doi.org/10.1007/BF01895954)
[Jing–Mudgal, §1](https://link.springer.com/article/10.1007/s00208-024-02932-7).

**Proposition.** Applying the unphased compression with the
necessary-condition pair estimate, followed by the same cyclic
construction, yields coefficient $c_h/(2h)^{(h-1)/h}$.

**Proof.** With $\eta=0$, retention has probability $1/h$ for
$a\ne0$ and probability one for $a=0$. A retained pair with
equal labels requires the centered residue of $(a-b)m\theta$
modulo $m$ to have absolute value less than $1/h$. This necessary
condition has probability $2/(hm)$. The proof of (1) using this
pair estimate gives limiting coefficient
$r^{-\alpha}(1/h-1/(hr))$. This is
$(2h)^{-\alpha}g(r/(2h))$, which proves the proposition.
The phased bound improves this derived coefficient by
$(2h)^{(h-1)/h}$, including a factor of two at $h=2$, where the
unphased coefficient is the published $1/(3\sqrt3)$.
[Bailleul–Riblet, Lemma 2.3 and Theorem 2.2](https://arxiv.org/html/2605.03181v1#S2.SS1).

## Offline checks

Run `python3 experiments/erdos530/bh/check.py` from the repository root
with Python 3.10 or later. The script integrates the original floor
conditions by rational subdivision of the $(\theta,\eta)$ unit square
for 336 cases, covering $h=2,3,4,5$, $m=1,2,3,5$ and every unordered
pair from $[-3,3]\cap\mathbb Z$. Within each open $\theta$ interval
the ordered $\eta$ boundaries are affine and the indicator on each
strip is constant, so midpoint integration of the strip lengths is
exact. The script also constructs the Bose–Chowla logarithms for
$q=2,3,5$ and $h=2,3,4,5$ and checks all multisets of length $h$
for distinct modular sums in each of the twelve groups.
