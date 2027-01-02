# Largest Sidon subsets in random intervals and a 0.63818 upper bound for Erdős #530

Write $s(B)$ for the largest size of a Sidon subset of $B$, with all unordered
pair sums distinct, doubles included. Let $\ell(N)$ be the minimum of $s(B)$
over $N$-element subsets of the reals. Put $[M]=\{1,\dots,M\}$ and
$$
 h_q(t)=1-(1-q)^t,\qquad
 F(q)=\max_{t\in\mathbb N,\ t\ge1}\frac{h_q(t)}{\sqrt{qt}},
 \qquad v_*=\max_{x>0}\frac{1-e^{-x}}{\sqrt x}.
$$
Here $0<q<1$. The discrete maximum exists since the terms tend to zero.

**Attribution.** The sharp random-sample theorem is due to
[Jialin He, Theorem 1.1 and §3](https://github.com/jeffreyhe2048/deferred-container-applications)
using [Tianchi Yang's deferred containers, Theorem 1.3 and Lemma 4.7](https://arxiv.org/pdf/2611.39808v1).
We obtained the result independently. He's coefficient on the scale $\sqrt M$
is $\beta(q)=\sqrt q\,F(q)$. The step for Erdős #530 is to choose a sample
of the required size and then let $q$ decrease to zero. Neither preprint
states this consequence. See [§7](#7-context-and-scope) for the comparison.

**Theorem (paper proof).** Let $B_M$ be obtained by retaining each point of
$[M]$ independently with probability $q$. For every fixed $q$ and every
$\kappa>\sqrt q F(q)$, there is $c>0$ such that, for all sufficiently large $M$,
$$
 \Pr\{s(B_M)\ge\kappa\sqrt M\}\le e^{-c\sqrt M}.                   \tag{1}
$$
Consequently $s(B_M)/\sqrt{qM}\to F(q)$ in probability. For **every** sequence
of integers $0\le N_M\le M$ with $N_M/M\to q$, a uniform $N_M$-element sample
$B_M$ satisfies $s(B_M)/\sqrt{N_M}\to F(q)$ in probability as well.

**Corollary (paper proof).** For each integer $K\ge2$,
$$
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le F(1/K),
 \qquad
 \limsup_{N\to\infty}\frac{\ell(N)}{\sqrt N}\le v_*<0.63818.       \tag{2}
$$

The matching lower bound for the **random samples** comes from Singer
sections [upper-hosts, Proposition 3](../upper-hosts/NOTES.md). The optimal
constant for arbitrary sets remains open. In the upper bound we fix the
refinement level before sending $M$ to infinity. This
leaves room in the probability estimate to pay for all records. It also
makes almost all connected components of the popular edges into cliques of
the original graph. We can then divide each component's hit probability
equally among its sites. The resulting weights need only dominate the
expected size in total. They need not describe any actual selection rule.

## 1. Inputs from the refinement

The following are **Lean-checked inputs** on the accepted tree. We give
the parameters since the level used in the earlier large-event theorem
grows with $M$. We use the individual lemmas at a different level.

Set $m=\sqrt M$. We may suppose $\kappa<1$, by lowering it if necessary.
Indeed $h_q(t)\le\min(1,tq)$ gives $\sqrt q F(q)\le\sqrt q<1$.
Take $\sigma=\kappa/2$ and $A=1+\sigma+3/\sigma$. Eventually all Sidon
sets of size $\lceil\kappa m\rceil$ in $[M]$ are covered by $\exp(o(m))$
containers $C\subseteq[M]$ of size at most $Am$.
This is [OuterCoverK](../../../ErdosSwarm/Erdos530Marginal/OuterCoverK.lean),
`outer_cover_eventually` and `outerCost_div_sqrt_tendsto`,
since $\sigma(A-\sigma-1)=3>2$.

For each container use the leaves of `Thresholds.final L` for **any**
integer $L\ge1024$. Each Sidon target $I\subseteq C$ has a leaf with
record $Z\subseteq I$, live sites $U\subseteq C$, and a graph $G$ on the
live sites such that $I\setminus Z$ lies in $U$ and is independent in $G$.
Write $n=|U|$ and $e$ for the number of **ordered** adjacent pairs in $U$.
For $Am\ge1024L^2$ the bounds are
$$
 |Z|\le 12Am/L,\quad \Delta(G)\le L,\quad e\le nL,\quad
 P^2\le39(Am)^3L,\quad Q\le1024nL^3.                              \tag{3}
$$
Here $P$ counts ordered triples in $U$ satisfying $x+y=2z$, including
constant triples. $Q$ counts $a<b<c<d$ in $U$ with $a+d=b+c$ and no
edge on those four sites.
See [FinalRules](../../../ErdosSwarm/Erdos530Gap93/FinalRules.lean),
`final_rules` with [its fields](../../../ErdosSwarm/Erdos530Gap93/Data.lean),
and [TerminalBudgetA](../../../ErdosSwarm/Erdos530Marginal/TerminalBudgetA.lean),
`recordFrac_le_cap` at $x=L$ and lower live-size parameter zero
in `final_rules.record`. The live inclusion is
[`live_subset_of_mem_leavesT`](../../../ErdosSwarm/Erdos530Gap93/LargeEvent.lean).

By [LeafCount](../../../ErdosSwarm/Erdos530Marginal/LeafCount.lean),
`leaf_count_of_records` with $r=12/L$ and record cap $12Am/L$,
the number of leaves for **each** container is at most
$$
 \exp(\eta_L m),\qquad \eta_L=\frac{12A}{L}(1-\log(12/L)).         \tag{4}
$$
The rate is fixed once $L$ is chosen, and tends to zero as $L\to\infty$.

## 2. Popular components at a fixed level

Give an ordered pair $(x,y)$ two labels, its signed difference $y-x$ and
its sum $x+y$, distinguished by kind. The load counts ordered adjacent
pairs with that label. Both orientations contribute to a sum. A label is
popular if its load is at least $\theta$, a positive integer. Keep in $H$
just the edges of $G$ with at least one popular label. This is symmetric
since reversing a pair negates its difference and preserves the corresponding
load. Use the original loads throughout.

**Lean inputs.** If $b$ labels are popular, then $b\theta\le2e$.
At most $140L^2$ ordered pairs of distinct nonadjacent sites have any
one label. See [PopularClique](../../../ErdosSwarm/Erdos530Marginal/PopularClique.lean),
`mul_card_popularLabels_le` and `card_nonedge_label_le`.
Put $R=L+1$. By [PopularComponent](../../../ErdosSwarm/Erdos530Marginal/PopularComponent.lean),
`card_walkBad_le` and `isClique_component`, at most
$$
 140L^2(1+b)^{2R}                                                \tag{5}
$$
vertices lie in components of $H$ which fail to be cliques in $G$.

To recall the argument, each popular step acts as $x\mapsto\pm x+a$,
with at most $b$ choices. Pad walks by identities. Two walks of length
at most $R$ from the same site give two maps, hence a prescribed difference
or sum of their endpoints. Distinct nonadjacent endpoints give at most
$140L^2$ ordered possibilities and each determines the start. Outside
the resulting exceptional set the whole radius-$R$ ball is a clique of
$G$. A shortest path reaching distance $R$ would then give its start at
least $R$ neighbours, contradicting (3). So this ball is the component.
In particular **every** vertex of a nonclique component is exceptional.

**Application (paper proof).** Choose a fixed integer $J\ge1$ and take
$\theta=\lceil m/J\rceil$. Then $b\le 2ALJ$, so (5) is bounded by
$B=140L^2(1+2ALJ)^{2(L+1)}$, independent of $M$. Call a component
good if it is a clique of $G$. On a good component of size $t$ give each
site weight $w_x=h_q(t)/t$. On all other components use zero. With
$D=qF(q)^2$ we have
$$
 \sum_{x\in T} w_x^2\le D\quad\text{for every component }T,
 \qquad
 \mathbb E\,s_G(B_M\cap U)\le B+\sum_{x\in U}w_x,                 \tag{6}
$$
where $s_G$ maximizes the size of an independent Sidon subset of the
given sites. Indeed a good component contributes at most one and has
probability $h_q(t)$ of being hit. Its squared mass is $h_q(t)^2/t$.
Edges joining different components can only decrease the maximum.

## 3. Packing products by distance

**Paper proof using a Lean input.** For the above weights one may discard
at most
$$
 T_0=4e(140L^2+\theta)+e+2P+6Q                                 \tag{7}
$$
unordered pairs of distinct sites so that for each distance $d>0$
the remaining pairs are disjoint and all endpoints belong to at most
two components of $H$. Equivalently, excluding both orientations
costs at most $2T_0$ **ordered** pairs for this conclusion on each
positive distance (one common exclusion set over all distances).

First discard all edges and the pairs in the symmetric exception set of
[DistanceCharge](../../../ErdosSwarm/Erdos530Marginal/DistanceCharge.lean),
`exists_distance_charge`. Counting ordered exceptions against unordered
pairs only enlarges the bound. This set costs at most the first term
of (7). Its property is that for a surviving ordered pair $(x,y)$,
if $(x,u)$ is an edge and $(y,v)$ has distinct entries and shares a
label with $(x,u)$, then both are edges of $H$. Indeed a failure
requires the opposite pair to be a nonedge or an edge at a label of
load below $\theta$. Each ordered edge has two labels and we include
reversals of the exceptions.

Mark both members of every intersecting comparison of two different
pairs at the same distance. There are at most $P$ such comparisons,
by the three-term progression they form. Also mark both members of
every disjoint comparison whose four sites induce no edge. There
are at most $3Q$ such comparisons, since the four sorted sites have
equal outer and inner sums, and admit only three pairings. Discard all
marked pairs.

For a surviving comparison $\{x,x+d\},\{u,u+d\}$ there is a cross edge.
If parallel, its opposite shares the signed difference $u-x$ when
oriented from the first pair to the second. If crossed, its opposite
shares the sum $x+u+d$. Thus the exception property, using either
orientation of the first pair, gives a matching of two edges of $H$.
Fixing any surviving pair now puts every other pair at that distance
in the same two components. This proves (7). The argument uses the
comparison method of t-b90d515265 and is included here in full.

Put $z_x=w_x/\sqrt D$ on $U$ and zero elsewhere. Each $z_x\in[0,1]$.
If $t_d$ pairs were discarded at distance $d$, (6) and disjointness give
$$
 \sum_x z_x z_{x+d}\le1+t_d.
$$
Indeed on the surviving pairs use $2ab\le a^2+b^2$ and total squared
mass at most two on the two components. For a positive integer $W$,
sum over the $M+W-1$ windows $(i-W,i]$, $1\le i\le M+W-1$.
The sum of window sums is $W\sum_x z_x$. The sum of their squares is
at most $Wn+W(W-1)+2WT_0$, by weighting the bound at distance
$d<W$ by $2(W-d)$. Cauchy–Schwarz yields
$$
 \left(\sum_x w_x\right)^2\le
 D(M+W-1)\left(1+\frac{n-1+2T_0}{W}\right).                     \tag{8}
$$

## 4. Choosing the constants and proving (1)

**Paper proof.** Fix $q$ first, in particular $q=1/K$ for (2), and
then choose $\kappa$ as in §1. Let $g=(\kappa-\sqrt D)/3>0$. After choosing $A$ as
in §1, choose $L\ge1024$ so large that
$$
 12A/L\le g,\qquad \eta_L<g^2/A.
$$
Choose $\delta>0$ with $\sqrt D(1+\delta)<\sqrt D+g$, then an
integer $J$ so large that $8AL/J<\delta^2$. Keep all of these fixed.
From (3) and (7), uniformly over all leaves of all the containers,
$$
 n+2T_0\le (8AL/J)M+O_{A,L}(m^{3/2}).
$$
Here $e\le ALm$, $\theta\le m/J+1$, $Q=O_{A,L}(m)$ and
$P=O_{A,L}(m^{3/2})$. Eventually $n+2T_0\le\delta^2 M$.
With $W=\lceil\delta M\rceil$, (8) bounds the weight sum by
$\sqrt D(1+\delta)m$. The fixed $B$ in (6) fits in the strict slack
for large $M$. Hence the mean in (6) is at most $(\sqrt D+g)m$.

If $s(B_M)\ge\kappa m$, choose a Sidon subset of exactly
$\lceil\kappa m\rceil$ points. Its container and leaf give, by (3),
$$
 s_G(B_M\cap U)\ge (\kappa-g)m=(\sqrt D+2g)m.
$$
For a given leaf, changing one retention bit changes this maximum by at
most one, by removing the changed site. Thus the probability is at most
$\exp(-2g^2m/A)$ by bounded differences on at most $Am$ sites
([SidonNumber](../../../ErdosSwarm/Erdos530Marginal/SidonNumber.lean),
`sidon_tail`, a **Lean input**, with deletion probability $1-q$).
All leaves were specified independently of the random bits. The union
bound using (4) and §1 gives
$$
 \exp\{o(m)+(\eta_L-2g^2/A)m\}\le \exp(-g^2m/(2A))
$$
eventually. This proves (1). The choice of level is essential here.
[LargeEventK](../../../ErdosSwarm/Erdos530Marginal/LargeEventK.lean)
uses $L=\lceil m^{1/8}\rceil$ in `large_event_of_mean`, so we have given
the union bound separately.

## 5. Matching lower bound for samples and passage to (2)

**Paper proof with a cited lower construction.** Here is the argument of
[upper-hosts, Proposition 3](../upper-hosts/NOTES.md) for independent
samples. Take a maximizing integer $t$. The prime number theorem gives
a prime $p\sim\sqrt{M/t}$ and Singer gives a cyclic Sidon set of $p+1$
residues modulo $v=p^2+p+1$. All but $o(v)$ residue classes in $[M]$
have size $t$, since $M=tv+o(v)$. The number of occupied residues has
mean $vh_q(t)+o(v)$ and variance at most $v/4$ by independence. Thus
with probability tending to one the occupied fraction differs from
$h_q(t)$ by $o(1)$, for instance allowing $v^{-1/4}$ fluctuation from
its mean fraction. Some translate of the cyclic set meets at least the
average number of occupied residues, namely $(p+1)$ times that fraction.
Take one surviving representative per such residue. Reduction of an
equality of sums identifies the unordered residue pairs, hence the sites.
This proves the lower bound $(\sqrt q F(q)-o(1))m$. Together with (1)
it proves convergence in probability.

The function $\sqrt q F(q)$ is continuous for $0<q<1$ since the
terms $h_q(t)/\sqrt t$ have a uniform tail bound $1/\sqrt t$.
Order $[M]$ by independent uniform $[0,1]$ labels. The first $N_M$
sites are uniform without replacement. For any fixed $0<q_-<q<q_+<1$,
with probability tending to one they contain the sites labelled at most
$q_-$ and are contained in those labelled at most $q_+$, by the law of
large numbers. Monotonicity of $s$, the independent-sample result
and continuity give convergence after dividing by $m$ to $\sqrt q F(q)$,
and $\sqrt{N_M}/m\to\sqrt q$. In particular, with $K$ fixed, $M=KN$ and $N_M=N$, for each
$\epsilon>0$ and every sufficiently large $N$ some $N$-element
$B\subseteq[KN]$ satisfies $s(B)\le(F(1/K)+\epsilon)\sqrt N$.
Embedding the integers in the reals preserves all sum equalities.
This proves the first inequality in (2).

Let $a=-\log(1-q)$. For each $t$,
$$
 \frac{h_q(t)}{\sqrt{qt}}
 =\sqrt{a/q}\,\frac{1-e^{-at}}{\sqrt{at}}\le\sqrt{a/q}\,v_*.
$$
The continuous objective tends to zero at both ends and is positive.
Since $a/q\to1$ as $q\downarrow0$, taking $K\to\infty$ gives (2).
In fact $F(q)\to v_*$ by taking $t$ nearest to $x_*/a$ for a maximizer
$x_*$. The order of these limits requires no uniformity in $q$.

**Numerical enclosure (paper argument and exact arithmetic).**
The derivative of $(1-e^{-x})/\sqrt x$ has the sign of $1+2x-e^x$.
Strict convexity of $e^x-1-2x$, its negative derivative at zero and
growth at infinity give a unique positive root $x_*$. At this root
$v_*^2=4x_* /(1+2x_*)^2$, decreasing as a function of $x_*$ above
$1/2$. The checker brackets $x_*$ using rational Taylor sums for $e^x$.
Through degree $r$ the omitted tail is at most its first term divided
by $1-x/(r+2)$ for $0<x<r+2$. The resulting inequalities certify
$0.63817<v_*<0.63818$.

## 6. Reproducing the exact computations

Run in this directory and compare against [the expected output](check.log).

```sh
python3 -ISB check.py > /tmp/flat530.log
cmp /tmp/flat530.log check.log
```

[The checker](check.py) uses only integer arithmetic and rational
fractions. It certifies $0.6381726863389514<v_*<0.6381726863389515$
by the Taylor estimate in §5. For $K=2,3,4,8,16,32,64,100$ it computes
$D=q F(q)^2$ at $q=1/K$ by maximizing $h_q(t)^2/t$ for $1\le t\le3K$.
In each case $D\ge1/(3K)$ on that range, while larger indices give
strictly less. With $u$ the lower endpoint above, it checks
$$
 D\le u^2\sum_{j=1}^{48}q^j/j < v_*^2(-\log(1-q)).
$$
The series bound follows by integrating the finite geometric sum on
$[0,q]$. These finite checks supplement the argument for all $q$ in §5.

For $q=1/3$ the checker enumerates all 40,069 graphs on subsets of
$[6]$, including the empty graph, at each $\theta=1,2,3,7$. It takes
$R=1+\Delta(G)$ and replaces $140L^2$ in (5) and (7) by the actual
maximum nonedge load over labels of distinct sites. It checks the
exceptional components, the squared weights and all 2,310,533
graph and retained-set combinations per threshold. The independence
number is computed by branching on whether to include the last site.
It also checks the charged pairs, the matchings, (8) at $W=1,3,M+1$
and the preceding sum of squares, using $M=\max U$ or $1$ for empty $U$.
The graph tests are finite sanity checks. They give no asymptotic
estimate by themselves.

As a negative test, the following command must report
`invalid v* enclosure` and exit nonzero even with optimization.

```sh
sed 's/0.6381726863389515/0.63817268633895145/' check.py | python3 -ISBO -
```

## 7. Context and scope

Tianchi Yang, [*Hypergraph containers with deferred constraints*](https://arxiv.org/abs/2611.39808v1)
(29 November 2026), Theorem 1.3, determines the number of Sidon subsets
of $[M]$ up to a factor $\exp(o(\sqrt M))$. The weighted Erdős–Turán
estimate in [Lemma 4.7](https://arxiv.org/pdf/2611.39808v1#page=19)
assigns weight $|P|^{-1/2}$ to each site of a small part $P$ and bounds
the sum of $\sqrt{|P|}$ over those parts by $(1+o(1))\sqrt M$.
Compare the distance and window estimates in §3.

Jialin He, [*Sidon Sets in Random Hosts with Random Weights*](https://github.com/jeffreyhe2048/deferred-container-applications/blob/main/Sidon_Sets_in_Random_Hosts_with_Random_Weights.pdf)
(paper 5, 1 December 2026), applies Yang's method to random hosts.
Theorem 1.1 gives the sharp size in $[M]_q$ for fixed $q$, including
the exponential upper tail in (1). Section 3 treats uniform samples of
size $\lfloor qM\rfloor$. The two normalizations agree since
$$
 \beta(q)=\max_{t\ge1,\ t\in\mathbb N}\frac{1-(1-q)^t}{\sqrt t}
         =\sqrt q\,F(q).
$$
These results predate the independent argument above. Both works are
preprints, as yet unrefereed.

For #530 it suffices to take $q=1/K$ and $M=KN$ in He's fixed-size result.
Some $N$-point sample then has $s(B)\le(F(1/K)+o(1))\sqrt N$.
Taking $N\to\infty$ first and then $K\to\infty$ gives (2), including
the weaker $1/\sqrt2$ upper bound. This use of the theorem requires no
estimate for a density varying with $M$. Neither preprint states the
bound for $\ell(N)$.

Phal and Gemini, *An Upper Bound Below $\sqrt N$ for Guaranteed Sidon
Subsets of $N$-Element Sets*, §1 (Formal Conjectures PR #8984), give
the earlier strict upper bound and the real-set convention. For Singer
covering and the $1/(3\sqrt3)$ lower bound see Bailleul and Riblet,
[arXiv:2605.03181](https://arxiv.org/abs/2605.03181). The earliest
$2/(3\sqrt3)$ lower bound found in the supplied references is the
[3 October 2026 sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex).
See also Park, [Zenodo 10.5281/zenodo.24528338](https://doi.org/10.5281/zenodo.24528338).
The wider literature was not checked. No priority claim is made.
