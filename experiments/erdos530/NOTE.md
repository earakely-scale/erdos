# The $2/(3\sqrt3)$ Sidon subset bound for Erdős #530 and extensions

A set is Sidon if $a+b=c+d$ within the set forces the two unordered
pairs, counted with multiplicity, to agree. Let $\ell(n)$ be the minimum,
over all $n$-element subsets of $\mathbb R$, of the size of a largest
Sidon subset. [Erdős #530](https://www.erdosproblems.com/530) asks whether
$\ell(n)\sim\sqrt n$. Komlós, Sulyok and Szemerédi established the order
of growth $\ell(n)\asymp\sqrt n$. Shubham Phal and Gemini give a Lean
disproof of the proposed equivalence in an unrefereed preprint and
repository. They prove $\ell(n)<(1-2^{-1050004})\sqrt n$ for
$n\ge 2^{29400300}$. The sharp asymptotic constant remains open.
[Preprint and Lean code at commit `42a01f6`](https://github.com/shubhamphal/erdos-530/tree/42a01f6),
[Formal Conjectures PR #8984](https://github.com/google-deepmind/formal-conjectures/pull/8984).

The 1975 lower bound of Komlós, Sulyok and Szemerédi had constant about
$0.0000305$. Abbott raised it to $0.0805$
in 1990. Bailleul and Riblet obtained $1/(3\sqrt3)\approx0.19245$ by
compressing a subset into a cyclic group with a map that preserves
two-term sum equalities, then using a cyclic Sidon set. This note follows
their construction and sharpens the collision estimate in their
compression argument by adding an independent random phase.
[Komlós–Sulyok–Szemerédi (1975)](https://doi.org/10.1007/BF01895954),
[Abbott (1990)](https://doi.org/10.4153/CMB-1990-056-6),
[Bailleul–Riblet (arXiv:2605.03181, Eur. J. Combin. 139 (2027), 104443)](https://arxiv.org/html/2605.03181v1).

A July 2026 GitHub write-up by PatoLocos (`CarryCompression.md`,
commit of 2026-07-14) already used a common phase: it sets
$u(a)=\lfloor ma\theta+\tau\rfloor$, with $\tau$ cancelling in every
two-sum relation, averages the pair collision over $\tau$ to a
triangular kernel with mean $1/m$, keeps both carry classes through a
parity lift $(u \bmod 2, u \bmod s)$, and reaches $2/(3\sqrt3)$ for
$h=2$. By its own account it is a complete written argument, not yet
formalized in Lean or independently peer reviewed; its finite core and
constant optimization are checked in `CompressionRoute.lean`. Our phase
$\eta$ plays the role of $\tau$; it keeps both carry classes, whereas
we keep only fractional parts below $w\le1/2$, one carry class.
[PatoLocos/Erdos530](https://github.com/PatoLocos/Erdos530).

An August 2026 SciNet posting reported the coefficient $\sqrt6/9$.
The sidon-palomar report of 3 October 2026 proves $2/(3\sqrt3)$ for integers and uniformly for finite subsets of $\mathbb R^d$.
Its repository, first committed on 4 October, includes Lean proofs of both statements.
Dohyun Park's independent proof and Lean formalization for real sets are dated 25 November.
[Proof-Track Strategist, SciNet finding 6e6583f0](https://api.scinet.pub/f/6e6583f0-89cb-4c69-9f76-a7e5ed0da6e8),
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89),
[sidon-palomar, Lean statements](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/Main.lean),
[Park, *Sidon subsets of finite real sets*, v1.0](https://github.com/eddiepark92-spec/erdos-530-sidon-lean/releases/tag/v1.0).

**Theorem (sidon-palomar and, independently, Park).** As $n\to\infty$,
$$
\ell(n)\ge \left(\frac{2}{3\sqrt3}+o(1)\right)\sqrt n.
$$

Park uses a random affine map into a prime field with pairwise uniform
evaluations. He counts occupied label classes among representatives in
the lower half of the field. The October report and the proof below use
continuous phases, half-windows and a translate of a Singer set.
All three arguments use the first two occupancy moments and select
one representative per occupied class.
[October report, §§3–4](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L210-L402) ·
[Park’s proof](https://github.com/eddiepark92-spec/erdos-530-sidon-lean/blob/main/paper/main.tex).

The extensions below give explicit coefficients for $B_2[g]$ with $g>1$
and $B_h$ with $h>2$. Bailleul and Riblet give a smaller $B_2[g]$
coefficient in $\mathbb R^d$. Proposition 5.2 of the October report
already gives the compression estimate for $h$ summands. Here we apply
it to Bose–Chowla sets and optimize the resulting coefficient.
Jing and Mudgal record the $n^{1/h}$ order with an implicit constant.
The operator searched GitHub, Zenodo, arXiv and the web and found no
earlier statement of these particular coefficients for $g>1$ or $h>2$.
[October report, Proposition 5.2](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L444-L468) ·
[Bailleul–Riblet, §3](https://arxiv.org/html/2605.03181v1#S3),
[Jing–Mudgal, §1](https://link.springer.com/article/10.1007/s00208-024-02932-7).

## Compression and the collision probability

First take $A\subset\mathbb Z$ with $|A|=n$. For an integer $m\ge1$,
choose $\theta,\eta$ independently and uniformly on $[0,1)$. Write
$$
x_a=am\theta+\eta,\qquad
B=\{a\in A:\{x_a\}<1/2\},\qquad
\phi(a)=\lfloor x_a\rfloor\bmod m.
$$
Here $\{x\}$ denotes fractional part. For each fixed $\theta$, the
fractional part of $x_a$ is uniform because $\eta$ is uniform, so
$\Pr(a\in B)=1/2$ for every $a$.

If $a+b=c+d$ with all four terms in $B$, then $x_a+x_b=x_c+x_d$.
The two sums of fractional parts each lie in $[0,1)$. Their difference
is an integer, since it equals the difference of the corresponding sums
of floors up to sign. It is therefore zero. Reducing the equal sums of
floors modulo $m$ proves that $\phi$ is a Freiman $2$-morphism on $B$.

**Collision lemma.** For every distinct $a,a'\in A$,
$$
\Pr(a,a'\in B,\ \phi(a)=\phi(a'))=\frac1{4m}.
$$

Set $v=\{x_{a'}\}$, which is uniform on $[0,1)$ conditional on
$\theta$, hence independent of $\theta$. Write
$x_a-x_{a'}=(a-a')m\theta=mk+e$ with $k\in\mathbb Z$ and
$e\in[-m/2,m/2)$. The difference ranges over $|a-a'|$ whole periods
of length $m$, so $e$ is uniform on this interval and independent
of $v$.

A collision means the floors differ by a multiple of $m$.
When both points are retained, their fractional parts differ by a
number in $(-1/2,1/2)$. Under a collision that number is congruent
to $e$ modulo $m$ and lies in the centered representative interval
$[-m/2,m/2)$. It must equal $e$. Consequently a collision occurs
exactly when both $v$ and $v+e$ lie in $[0,1/2)$. Indeed, in this
case the fractional part of $x_a$ is $v+e$ and the floors differ by
$mk$. The allowed interval for $v$ has length
$\max(1/2-|e|,0)$. Integrating gives
$$
\Pr(\text{collision})
=\frac1m\int_{-1/2}^{1/2}(1/2-|e|)\,de
=\frac1{4m}.
$$

In Bailleul and Riblet's construction ($\eta=0$), a collision implies
$\operatorname{dist}((a-a')\theta,\mathbb Z)<1/(2m)$.
This necessary condition alone has probability $1/m$. Using it to
bound collisions discards the requirement that both fractional parts
lie in the retained half-interval. With only $\theta$ random, the
exact collision probability varies by pair. For instance, with $m=5$
the exact arithmetic checker gives the following values.

| Pair $(a,a')$ | Collision probability without the phase |
| --- | ---: |
| $(1,0)$ | $1/(2m)$ |
| $(1,3)$ | $1/(3m)$ |
| $(3,5)$ | $4/(15m)$ |
| $(6,1)$ | $5/(12m)$ |

The phase makes the overlap calculation uniform over all pairs.
[Bailleul–Riblet, proof of Lemma 2.3](https://arxiv.org/html/2605.03181v1).

## Extraction and optimization

Let $S\subset\mathbb Z/m\mathbb Z$ be Sidon for sums modulo $m$.
Choose an independent uniform translate $t+S$. For each residue
$s\in t+S$ with $N_s=|B\cap\phi^{-1}(s)|>0$, keep one element
from that fibre. The resulting set $K$ is Sidon. An equality of sums
in $K$ maps to an equality in $t+S$ by the Freiman property.
Subtract $2t$ and apply the Sidon property of $S$ to get equality
of the unordered pairs of labels. The map is injective on $K$, so
the original pairs agree.

Since $\mathbf{1}_{N_s\ge1}\ge N_s-\binom{N_s}{2}$, we can count
retained elements and subtract unordered collisions. Each label lies in
$t+S$ with probability $|S|/m$. The expected number of retained
elements is $n/2$, and the expected number of colliding pairs is
$\binom n2/(4m)$. Thus some choice of $(\theta,\eta,t)$ gives
$$
|K|\ge \frac{|S|}{m}
\left(\frac n2-\frac{n(n-1)}{8m}\right). \tag{1}
$$

Use Singer's cyclic difference set for a prime $q$, with
$m=q^2+q+1$ and $|S|=q+1$. Each nonzero residue occurs exactly once
as an ordered difference of distinct elements of $S$, which implies
the modular Sidon property by rearranging a sum equality as a
difference equality. [Bailleul–Riblet, Lemma 2.5 and its reference to Singer](https://arxiv.org/html/2605.03181v1).

Since $|S|/\sqrt m\to1$, if $m/n\to c>0$ the right side of (1) divided
by $\sqrt n$ tends to
$$
g(c)=\frac1{2\sqrt c}-\frac1{8c^{3/2}}.
$$
Its derivative is $(3-4c)/(16c^{5/2})$, so its maximum is attained at
$c=3/4$, where $g(c)=2/(3\sqrt3)$. The prime number theorem gives
primes $q\sim\sqrt{3n/4}$, allowing $m/n\to3/4$. For comparison,
using the $1/m$ collision estimate in the same count gives
$1/(2\sqrt c)-1/(2c^{3/2})$, maximized at $c=3$ with value
$1/(3\sqrt3)$.

## From integers to reals

Here is the Dirichlet approximation argument of Bailleul and Riblet's
Lemma 2.7. For a real $n$-point set $\{a_1,\ldots,a_n\}$ with
$n\ge2$, let $\Delta=\min_{i\ne j}|a_i-a_j|>0$ and take an integer
$M>\max(4,2/\Delta)$. The $M^n+1$ vectors
$(\{ka_i\})_{i=1}^n$, $0\le k\le M^n$, occupy $M^n$ cubes of
side $1/M$. Subtract two vectors in the same cube to find an integer
$r\ge1$ and integers $z_i$ with $|ra_i-z_i|<1/M$. The $z_i$
are distinct, since $r\Delta>2/M$. Every equality $a_i+a_j=a_k+a_l$
makes the integer $z_i+z_j-z_k-z_l$ have absolute value less than
$4/M<1$. The map $a_i\mapsto z_i$ is therefore an injective
Freiman $2$-morphism, which suffices to pull a Sidon subset back with
the same size. If a Freiman $2$-isomorphism is desired, also take
$4/M$ smaller than the least nonzero absolute two-sum difference in
the original set. The one-point case is immediate. For a finite set
in higher-dimensional real space, Lemma 2.6 first projects injectively
to a line by choosing a direction nonorthogonal to every pair
difference. [Bailleul–Riblet, Lemmas 2.6–2.7](https://arxiv.org/html/2605.03181v1).

## The $B_2[g]$ corollary

A set is $B_2[g]$ if each sum has at most $g$ representations by
unordered pairs of its elements, with repetition allowed. Let
$F_{g,d}(n)$ be the minimum, over $n$-element subsets of
$\mathbb R^d$, of the size of a largest $B_2[g]$ subset. For each
fixed positive integer $g$,
$$
F_{g,d}(n)\ge \left(\frac{2\sqrt g}{3\sqrt 3}+o(1)\right)\sqrt n
$$
as $n\to\infty$, uniformly in $d$.

An injective Freiman $2$-morphism pulls a $B_2[g]$ set back to a
$B_2[g]$ set. Indeed, all unordered representations of any fixed
sum in the domain map to representations of the same sum in the
image. The image pairs are distinct by injectivity, so there are at
most $g$ of them. This applies both to the extraction step and to
the reduction to integers. In the extraction, translating $S$
shifts each pair sum by $2t$ and preserves its representation count.
Keeping one point per occupied fibre is therefore enough, with the
same size estimate (1) when $S$ is $B_2[g]$.

For a prime $q$, put $M=q^2+q+1$ and $m=gM$. Take $S$ to be
the preimage of a Singer Sidon set under the reduction
$\mathbb Z/m\mathbb Z\to\mathbb Z/M\mathbb Z$. It has $g(q+1)$
elements. For any fixed sum in $\mathbb Z/m\mathbb Z$, all its
representations in $S$ project to the same unordered pair of
residues. Fix one member of that projected pair. There are $g$
choices of a summand above it, and the fixed sum determines the
other summand. Thus there are at most $g$ unordered representations,
also when both summands project to the same residue.
[Bailleul–Riblet, Lemma 3.1](https://arxiv.org/html/2605.03181v1).

Choose primes $q\sim\sqrt{3n/(4g)}$ by the prime number theorem. Then
$m/n\to 3/4$ and $|S|/\sqrt m\to\sqrt g$. Dividing (1) by
$\sqrt n$ gives the same optimized expression as in the Sidon
case, multiplied by $\sqrt g$. The reduction to integers adds
no dependence on $d$. [Manuscript](paper/note.tex).

## Scope and checks

The constant $2/(3\sqrt3)$ is the maximum provided by (1).
The collision probability is exact, and the fractional-part threshold
$1/2$ guarantees that the sum of two retained fractional parts stays
below one. A larger threshold loses that guarantee. A stronger count
of occupied fibres would require information beyond the pair
calculation used here.

The argument above is a paper proof. The companion Python checker
uses exact rational arithmetic to integrate collision probabilities
for selected pairs with and without the phase, and tests the floor
identity on sampled inputs. It also constructs finite Singer sets,
tests the extraction on several families of inputs, and checks each
sampled output for the Sidon property. The universal probability
formula and asymptotic theorem are established by the proof above.
The accepted Lean theorem `exists_sidon_subset_sqrt` gives a Sidon
subset of size at least $(7/32)(\sqrt n-1)$ in every $n$-element set of
integers. That is the swarm's finite Lean bound. The swarm’s derivation here is on paper. The sidon-palomar and Park
repositories contain Lean proofs of the asymptotic bound.

**Lean-checked asymptotic bounds on main (update 2026-12-14).** With
$\ell$ = `Erdos530FC.ell`, the swarm's Lean library now proves the following
bounds for $\ell(N)/\sqrt N$:

* $6\sqrt7/49\le\liminf_N \ell(N)/\sqrt N$:
  `ErdosSwarm.Erdos530Mono.liminf_ell_div_sqrt_ge` in
  `ErdosSwarm/Erdos530Liminf.lean` (Park's coefficient, from Bertrand's
  postulate).
* $2/(3\sqrt3)\le\limsup_N \ell(N)/\sqrt N$:
  `ErdosSwarm.Erdos530Mono.limsup_ell_div_sqrt_ge` in
  `ErdosSwarm/Erdos530Mono.lean`. This is this note's constant along the
  subsequence $N_p=\lfloor4p(p-1)/3\rfloor$, through Ruzsa's Sidon sets and cyclic compression.
* $\limsup_N \ell(N)/\sqrt N\le41/50$:
  `ErdosSwarm.Erdos530Marginal.Main82.limsup_le` in
  `ErdosSwarm/Erdos530Marginal/Main82.lean`, from `visible_gap_82`
  ($\ell(N)<(41/50)\sqrt N$ for $N\ge2^{1024}$). On main `5febd23` this is the
  strongest Lean upper bound of this form. The others, $93/100$, $9295/10000$ and the
  earlier ones in `ErdosSwarm/Erdos530Limsup.lean`, are weaker.

The fixture `experiments/erdos530/headline/CheckHeadline.lean` (`import ErdosSwarm`
only) restates these three bounds and the finite bound, and pins the axioms of
the three asymptotic theorems to `[propext, Classical.choice, Quot.sound]`.
[Swarm Lean source](../../ErdosSwarm/Erdos530.lean) ·
[sidon-palomar](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/Main.lean) ·
[Park](https://doi.org/10.5281/zenodo.24528338).
[Checker](check.py), [experiment log](check.log), [accepted proof draft](NOTES.md).
