# Counting Sidon sets in an interval and locating the first exceptional window

Write $[M]=\{1,\ldots,M\}$ and $m=\sqrt M$. A Sidon set has distinct
unordered pair sums, doubles included. Write $s(B)$ for the largest size
of a Sidon subset of $B$. All logarithms are natural unless marked otherwise.

**Theorem 1 (paper proof).** For every fixed real $z>0$,
$$
 \lim_{M\to\infty}\frac1m\log
 \sum_{\substack{I\subseteq[M]\\ I\ {\rm Sidon}}}z^{|I|}
 = C(z):=\max_{t=1,2,\ldots}\frac{\log(1+tz)}{\sqrt t}.             \tag{1}
$$
In particular there are $5^{(1/2+o(1))\sqrt M}$ Sidon subsets of $[M]$.
For a uniformly chosen one, $|I|/m$ tends to $2/5$ in probability.

**Corollary (paper proof, Erdős #862).** For the number $A_1(M)$ of
inclusion-maximal Sidon subsets of $[M]$,
$$
 \frac{\log 7}{\sqrt7}\le\liminf_M\frac{\log A_1(M)}m
 \le\limsup_M\frac{\log A_1(M)}m\le\frac{\log5}{2}.                 \tag{2}
$$
The constants in base two are between $1.061$ and $1.062$ for the lower
bound and between $1.160964$ and $1.160965$ for the upper bound.
The exponent for maximal sets is left open.

**Theorem 2 (paper proof, Erdős #530).** Fix $0<q<1$. Sample $B_M$ in
$[M]$ by independent retentions of probability $q$, or uniformly among
the $\lfloor qM\rfloor$-element subsets. For every fixed $\lambda>0$,
$$
 \lim_{M\to\infty}\frac1m\log\mathbb E\exp(\lambda s(B_M))
 = H_q(\lambda):=\max_{t=1,2,\ldots}
 \frac{\log(1+(e^\lambda-1)h_q(t))}{\sqrt t},
 \qquad h_q(t)=1-(1-q)^t.                                        \tag{3}
$$
For $2-\sqrt2\le q<a<1$ and any integer sequence $k_M/m\to a$,
$$
 \lim_{M\to\infty}-\frac1m\log\Pr\{s(B_M)\ge k_M\}
 =D(a\Vert q):=a\log(a/q)+(1-a)\log((1-a)/(1-q)).                 \tag{4}
$$
This gives the exact almost sure exponent of the first exceptional
$93/100$ window in §6. The maxima in (1) and (3) exist because the terms
are positive and tend to zero.

The common reason for the two formulas is a covering by cliques with
a budget on the **sum of the square roots of their sizes**. A clique of
size $t$ gives $t$ choices of one site and one empty choice in (1).
For (3) it gives a single possible contribution with probability $h_q(t)$.
A cyclic Sidon set with $t$ copies of each residue realizes these local
choices simultaneously. The input from the swarm is the
[flat-component proof](../upper-flat-components/NOTES.md), §§1–4.
Below, Lean-checked inputs are identified by name. The deductions here
are on paper. The finite tests in §7 are separate.

**Prior work.** [Tianchi Yang, Theorem 1.3 and Lemma 4.7](https://arxiv.org/pdf/2611.39808v1)
already gives the count at $z=1$ and the weighted Erdős–Turán estimate
behind the square-root bound. [Jialin He, Corollary 3.2](https://github.com/jeffreyhe2048/deferred-container-applications)
treats the weighted partition function. He's sharp random-sample theorem
(Theorem 1.1 and §3) concerns the typical size of a largest Sidon subset.
For its consequence for #530 see [the comparison in §7](../upper-flat-components/NOTES.md#7-context-and-scope).

## 1. A cover with a square-root budget

**Lemma (paper proof).** Fix $0<\kappa\le1$ and $\epsilon>0$.
For all sufficiently large $M$ there exists a family of at most
$e^{\epsilon m}$ descriptions $(R,\mathcal T)$ with $R\subseteq[M]$ and $\mathcal T$
a family of disjoint nonempty subsets of $[M]\setminus R$ such that
$$
 |R|\le\epsilon m,\qquad
 \sum_{T\in\mathcal T}\sqrt{|T|}\le(1+\epsilon)m.                 \tag{5}
$$
Every Sidon $I\subseteq[M]$ of size at least $\kappa m$ is contained in
$R\cup\bigcup\mathcal T$ for some description and meets each of its
parts $T$ at most once.

**Proof.** Take $\sigma=\kappa/2$ and $A=1+\sigma+3/\sigma$.
Then $\sigma(A-\sigma-1)=3>2$. The Lean results
[`outer_cover_eventually` and `outerCost_div_sqrt_tendsto`](../../../ErdosSwarm/Erdos530Marginal/OuterCoverK.lean)
give $e^{o(m)}$ containers of size at most $Am$. The
[definition of `Cover`](../../../ErdosSwarm/Erdos530Gap94/Data.lean)
uses a lower bound on the target size, so the same family covers all
sizes at least $\lceil\kappa m\rceil$.

Use the final refinement at a fixed integer $L\ge1024$ on each container,
taking $M$ sufficiently large that $Am\ge1024L^2$.
We recall the inputs of [the flat-component argument, §§1–3](../upper-flat-components/NOTES.md#1-inputs-from-the-refinement).
By [`final_rules`](../../../ErdosSwarm/Erdos530Gap93/FinalRules.lean),
[`recordFrac_le_cap`](../../../ErdosSwarm/Erdos530Marginal/TerminalBudgetA.lean)
and [`leaf_count_of_records`](../../../ErdosSwarm/Erdos530Marginal/LeafCount.lean)
(Lean), taking lower live-size parameter zero, $x=L$ for the record
bound and $r=12/L$ for the leaf count, there are at most
$\exp(\eta_L m)$ leaves per container, where
$\eta_L=(12A/L)(1-\log(12/L))$. The target follows a leaf with record
$Z\subseteq I$, $|Z|\le12Am/L$, and $I\setminus Z$ independent in the
leaf graph on the live sites $U$, $n=|U|\le Am$.

For clarity, the next facts are **paper consequences** of the cited
flat-component argument. Keep just edges with a sum or signed difference
carried by at least $\theta=\lceil m/J\rceil$ ordered edges, using a
fixed positive integer $J$. The connected components of this graph
which are cliques of the original graph are called good. All other
components together have at most
$B=140L^2(1+2ALJ)^{2(L+1)}$ sites, by (5) of that argument with
walk length $L+1$. This uses the Lean bounds
[`card_walkBad_le` and `isClique_component`](../../../ErdosSwarm/Erdos530Marginal/PopularComponent.lean).
After discarding at most $T_0$ unordered pairs as in its (7),
the surviving pairs at each positive distance form a matching supported
on at most two components. The estimate there uses
[`exists_distance_charge`](../../../ErdosSwarm/Erdos530Marginal/DistanceCharge.lean)
(Lean) and gives, uniformly in the leaves,
$$
 n+2T_0\le (8AL/J)M+O_{A,L}(m^{3/2}).
$$

Give every site in a good component of size $t$ weight $1/\sqrt t$.
Use weight zero everywhere else. Write $u_x$ for these weights.
The sum of squares on each component is at most one. At distance $d>0$,
the matching and $2ab\le a^2+b^2$ give
$\sum_x u_xu_{x+d}\le1+t_d$, where $t_d$ counts discarded pairs at $d$.
For $W=\lceil\epsilon M\rceil$, sum the weights in the $M+W-1$
length-$W$ integer windows meeting $[M]$. These sums have total
$W\sum_xu_x$. Their squares have total at most
$Wn+W(W-1)+2WT_0$, since each pair at distance $d<W$ occurs in
$W-d$ windows. Cauchy–Schwarz gives
$$
 \left(\sum_{\rm good\ T}\sqrt{|T|}\right)^2
 =\left(\sum_xu_x\right)^2
 \le (M+W-1)\left(1+\frac{n-1+2T_0}{W}\right).
$$

Choose $L$ first so that $\eta_L,12A/L<\epsilon/2$, then $J$ so
$8AL/J<\epsilon^2$. With both fixed, eventually $n+2T_0\le\epsilon^2 M$
and $B\le\epsilon m/2$. This gives (5) by putting the record and all
bad sites in $R$ and removing $R$ from the good components, dropping
empty parts. Independence of $I\setminus Z$ gives the required
intersection condition. The outer count costs at most $e^{\epsilon m/2}$
eventually. All descriptions are fixed before sampling any sites. $\square$

## 2. Small sets in the weighted count

**Lemma (paper proof).** For each $z>0$ the contribution $S_\kappa$
to (1) before taking logs from $|I|<\kappa m$ satisfies
$$
 \lim_{\kappa\downarrow0}\limsup_{M\to\infty}m^{-1}\log S_\kappa=0.
$$

**Proof.** The empty set gives the lower bound. Write $z_+=\max(1,z)$.
Below $m/\log^2 M$ even counting all subsets by $(Mz_+)^k$ at size
$k$ gives $e^{o(m)}$ in total. Otherwise take $u=k/m\le\kappa\le1$.
We need uniformity as $u$ decreases. Here are the finite conditions
in the [Lean proof of `outer_cover_eventually`](../../../ErdosSwarm/Erdos530Marginal/OuterCoverK.lean).
Set $x=m^{1/16}$, $\sigma=u/2$, $A=1+\sigma+3/\sigma\le8/u$ and
$$
 F=16(A-\sigma)^2(\sigma+1)+1218(A-\sigma)+12480.
$$
After $m\ge2^{512}$, the proof works whenever
$$
 x\ge\max\left(1,\frac{72}{u-\sigma},4(A-\sigma),
     \frac{F+1}{\sigma(A-\sigma-1)-2}\right).
$$
Indeed these imply the three hypotheses on $x$ of `outer_leaf_size`
and $ux^2\ge1$ for the first cover. The denominator in the last
fraction is one and the whole right side is $O(u^{-2})=O(\log^4 M)$,
so the conditions hold simultaneously. The log count
`outerCost M` is independent of $u$ and is $o(m)$.

Each container now contributes at most $(eAmz_+/k)^k$ by the binomial
bound (use $k!\ge(k/e)^k$). Thus the normalized log contribution at
this size is at most
$$
 o(1)+u\log(8ez_+/u^2).
$$
Summing over sizes adds at most $\log(M+1)/m$ to the largest normalized
log bound. The supremum of the displayed main term over
$0<u\le\kappa$ tends to zero. $\square$

## 3. Proof of Theorem 1

For one description, ignoring any further restrictions, the total weight
is bounded by
$$
 (1+z)^{|R|}\prod_{T\in\mathcal T}(1+|T|z)
 \le \exp\{m[\epsilon\log(1+z)+(1+\epsilon)C(z)]\}.
$$
The factor for $R$ allows any subset. Each part allows the empty choice
or one of its sites. Sum this over the descriptions and add $S_\kappa$.
Taking the normalized log and a limsup, then letting $\epsilon\downarrow0$
and $\kappa\downarrow0$, gives the upper bound by §2.

For the lower bound, fix $t\ge1$. For all sufficiently large $M$ take
the largest prime $p\le\sqrt{M/t}-1$ and put $v=p^2+p+1$. The prime
number theorem gives $p\sim m/\sqrt t$ and $tv\le M$. Singer's theorem
gives $r=p+1$ Sidon residues modulo $v$, including uniqueness for
doubles. See [Bailleul–Riblet, Singer lemma](https://arxiv.org/abs/2605.03181)
and the [interval construction in the October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex#L188-L195).
Each of these classes has $t$ representatives in $[tv]$. Choose at most
one from each class. Reduction modulo $v$ identifies the unordered
pair of residues in any sum equality, and the choices then identify
the points. All these partial transversals are distinct Sidon sets.
They give total weight $(1+tz)^r$. Taking the limit at each $t$ proves (1).

At $z=1$, the sign of the derivative of $\log(1+x)/\sqrt{x}$ for $x>0$
is the sign of $2x/(1+x)-\log(1+x)$. The latter decreases for $x>1$
and is negative at $4$ since $\log5>8/5$. Direct comparison at $1,2,3$
gives $4\log^2(1+t)<t\log^2 5$ (§7). Thus the unique maximizing integer
is $4$. It stays so in a neighborhood of $z=1$ by continuity and the
uniform tail $\log(1+2t)/\sqrt t\to0$ for $0<z\le2$.

For a uniform Sidon set $I$, (1) therefore gives for all sufficiently
small real $s$ of either sign
$$
 \lim_M m^{-1}\log\mathbb E e^{s|I|}
 =\tfrac12\log((1+4e^s)/5).
$$
The derivative at zero is $2/5$. Given any $\delta>0$, take $s>0$
small so the right side is less than $s(2/5+\delta)$, and use Markov's
inequality. The upper tail decays exponentially in $m$. Taking $s<0$
with the right side less than $s(2/5-\delta)$ does the same for the
lower tail. This proves the probability assertion.

## 4. Proof of (2)

The upper bound counts all Sidon sets. For the lower bound use §3 with
$t=7$ and choose **exactly** one representative from each class.
Each of the $7^r$ transversals extends to a maximal Sidon subset of $[M]$
by finiteness. In any maximal set containing such a transversal, let
$r_i\ge1$ count the sites in the $i$th chosen class **inside $[7v]$**.
Within each class take all consecutive positive gaps. They belong to
$\{v,2v,\ldots,6v\}$ and are distinct even across classes, since equal
positive differences would give equal sums in the maximal set. Hence
$\sum_i(r_i-1)\le6$. The set contains at most
$\prod_i r_i\le2^{\sum_i(r_i-1)}\le64$ transversals. Thus
$A_1(M)\ge 7^r/64$, proving (2). This addresses the count in
Formal Conjectures `ErdosProblems/862.lean`, which records the
Saxton–Thomason lower bound for the count of all Sidon sets and its
consequence for maximal ones.

## 5. Exponential moments for the random interval

**Paper proof of (3).** First take the independent model. If
$s(B_M)<\kappa m$ then $e^{\lambda s(B_M)}\le e^{\lambda\kappa m}$.
Otherwise a largest Sidon subset follows a description (5) and its
size is at most $|R|$ plus the number of hit parts. For a fixed
description the hit indicators are independent by disjointness. Thus
$$
 \mathbb E e^{\lambda s(B_M)}
 \le e^{\lambda\kappa m}+
 \sum_{(R,\mathcal T)}e^{\lambda |R|}
    \prod_{T\in\mathcal T}(1+(e^\lambda-1)h_q(|T|))
 \le e^{\lambda\kappa m}+
 e^{m[\epsilon(1+\lambda)+(1+\epsilon)H_q(\lambda)]}.
$$
Take the normalized log, a limsup and let $\epsilon,\kappa\downarrow0$.
Conversely, in the $r$ classes from §3 take one survivor from each
hit class in $[tv]$. Their number is binomial with parameters
$r,h_q(t)$, giving a lower bound $(1+(e^\lambda-1)h_q(t))^r$ on
the expectation. This proves the formula for independent sampling.

Here is the conditioning argument used twice below. Write
$E_M=\{|B_M|=\lfloor qM\rfloor\}$ in the independent model.
For every fixed $K$ and any $d\le Km$ specified sites, **uniformly**
over their retention patterns,
$$
 \Pr(E_M\mid\text{pattern})\ge e^{-o(m)}.                         \tag{6}
$$
Indeed if there are $j$ retentions the remaining binomial of length
$n=M-d$ needs exactly $b=\lfloor qM\rfloor-j$ successes. Eventually
$0<b<n$ and $b/n=q+O_K(1/m)$. At any $0\le b\le n$,
$$
 \frac{e^{-nD(b/n\Vert q)}}{n+1}
 \le\Pr(\operatorname{Bin}(n,q)=b)\le e^{-nD(b/n\Vert q)}.
$$
This follows by taking the ratio to the mass at parameter $b/n$,
where $b$ is a mode, with $0\log 0=0$ at the ends. Since the divergence
and its first derivative vanish at $q$ and its second derivative
$1/(x(1-x))$ is bounded near $q$, the cost $nD$ in (6) is $O_{K,q}(1)$.

At $d=0$ this permits conditioning the moment upper bound at cost
$e^{o(m)}$. For the lower bound, expose the $rt=O_t(m)$ template
sites. For the number $X$ of hit classes, $e^{\lambda X}$
is determined by the pattern, so its expectation restricted to $E_M$
is at least $e^{-o(m)}$ times its original expectation by (6).
Dividing by $\Pr(E_M)\le1$ preserves this lower bound. The conditional
law is uniform among sets of size $\lfloor qM\rfloor$. This proves (3).

## 6. Sharp upper-tail rate and the first start

For $q\ge2-\sqrt2$ we have $h_q(t)\le q\sqrt t$. At $t=1$ this is
equality, at $t=2$ use $2-q\le\sqrt2$, and at $t\ge3$ use
$(2-\sqrt2)\sqrt3>1$. The function $f(u)=\log(1+(e^\lambda-1)u)$
is increasing and concave for $u\ge0$, with $f(0)=0$. Hence
$f(h_q(t))\le f(\sqrt t\,q)\le\sqrt t\, f(q)$ and
$H_q(\lambda)=\log(1-q+qe^\lambda)$.

Still assuming $q\ge2-\sqrt2$, take $q<a<1$ and apply Markov's inequality to (3) with
$\lambda=\log(a(1-q)/(q(1-a)))>0$. Since
$\lambda a-H_q(\lambda)=D(a\Vert q)$, this gives the liminf in (4)
at least $D$. For the reverse inequality take $t=1$ in §3. Exactly
$k_M$ successes on these $r\sim m$ sites suffice and $k_M/r\to a$.
The binomial point bound in §5 gives probability
$\exp(-mD(a\Vert q)+o(m))$. By (6) it has the same exponent jointly
with $E_M$, and hence conditionally as well. This proves (4).
For smaller $q$ formula (3) still holds. No full upper-tail formula
at a change of maximizing $t$ is claimed.

**Almost sure consequence (paper proof).** Fix $2-\sqrt2\le q<a<1$
and integers $k_M$ with $k_M/m\to a$. In
one infinite sequence of independent retention bits of probability $q$,
let $W_M$ be the first integer $j\ge0$ such that $[j+1,j+M]$ contains
exactly $\lfloor qM\rfloor$ retained points and the retained points
contain a Sidon set of size at least $k_M$. Use infinity if absent.
Then with probability one $W_M$ is finite for all sufficiently large $M$
and
$$
 \lim_{M\to\infty}\frac{\log(1+W_M)}{\sqrt M}=D(a\Vert q).
$$
Indeed the one-window probability $r_M$ is eventually positive with
$-\log r_M/m\to D$ by (4) and (6). Apply
[the first-start lemma, equation (3)](../exceptional-window-distance/NOTES.md#from-one-window-probability-to-distance).
It uses a union bound over starts for early hits and independent disjoint
windows for late hits, with summable error probabilities in $M$.

In particular, take $q=186757/216000$ and
$k_M=\lceil(93/100)\sqrt{\lfloor qM\rfloor}\rceil$.
Then $q<a=(93/100)\sqrt q<1$ since $q<(93/100)^2$.
The [earlier rational enclosure](../exceptional-window-distance/check.log)
$8.62988045\cdot10^{-8}<D(a\Vert q)<8.62988046\cdot10^{-8}$
therefore applies to the **unrestricted** first start. This sharpens
both bounds of equation (1) in that note to a common limit.

## 7. Exact arithmetic and scope

Run here and compare with [the saved output](check.log).

```sh
python3 -ISB check.py > /tmp/flat-counts.log
cmp check.log /tmp/flat-counts.log
```

[The checker](check.py) encloses $\log n$ with $y=(n-1)/(n+1)$ by
summing $2y^j/j$ at the odd indices through 95. Integrating the
geometric series for $2/(1-y^2)$ gives the expansion, and the tail is
bounded by $2y^{97}/(97(1-y^2))$. All comparisons use fractions and
squaring of positive numbers. At each of four rational retentions
$q=585787/10^6,2/3,186757/216000,9/10$ the checker verifies the
hypotheses of §6 and directly encloses the scores at $e^\lambda=3/2,2,4$.
It compares the $t=1$ score to the $t=2$ score and to the upper bound
$\lambda/\sqrt3$ for all $t\ge3$.

For every $0\le M\le16$, the checker compares the entire count polynomial
from direct enumeration by unordered sums to a search that adds sites in
increasing order, rejecting a new site if any new positive difference
has already occurred. The criteria agree because a repeated positive
difference rearranges to a sum collision, and from an equality of two
different sorted pairs one may subtract the smaller first summand and
the smaller second summand to get a repeated positive difference.
The checker also tests the gap calculation on all 56 nonempty Sidon
subsets of seven positions.

At eight choices of $(M,v,t)$ the code enumerates every subset of $[M]$,
using zero-based indices. It counts Sidon sets by size, counts maximal
ones by testing single-site extensions, and computes $s(B)$ on every
mask by deletion. It checks the partial transversals coefficient by
coefficient against $(1+tz)^r$ and the maximal-set lower bound
$t^r/2^{t-1}$ by the argument of §4 with $t$ in place of seven.
At $\lambda=\log2$ it computes the sum of $2^{\#\text{hit classes}}$
over masks of each size $k$ directly and as the coefficient of $x^k$ in
$$
 (1+x)^{M-rt}\big(1+2((1+x)^t-1)\big)^r.
$$
This counts unrestricted outside sites and weights each nonempty class
by two. It compares against the sum of $2^{s(B)}$ and checks the product
moment at $q=1/3,2/3$. These are finite checks of the constructions.

As a negative test, this command must fail with “base two exponent” even
with Python optimization enabled.

    sed 's/1.160965/1.16096401/g' check.py | python3 -ISBO -

The motivation for the cover is the obstacle to a direct union bound
in [Phal–Gemini, proof strategy](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex#L153-L164).
For the general lower bound in #530 the earliest proof of $2/(3\sqrt3)$
in the supplied sources is the [October 2026 sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex).
See also [Park's independent argument](https://doi.org/10.5281/zenodo.24528338).
Neither that lower bound nor the worst-case upper bound for #530 changes
here. The two preprints cited in the introduction came to our attention
after the independent derivation above.
No priority claim is made.
