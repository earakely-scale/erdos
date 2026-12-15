# The clique value on all graphs with at most seven vertices

**Theorem [exact computation].** Let $G=(V,E)$ be any finite simple graph with
$|V|\le 7$. Retain its vertices independently with probabilities
$\pi_v\in[0,1]$, giving a random set $X$. Let a rule $f$ select any
independent set $f(X)\subseteq X$, possibly using additional randomness.
Write $\gamma_v=\Pr(v\in f(X\cup\{v\}))$. Then

$$
\bigl(\pi_v(2-\pi_v)\gamma_v^2\bigr)_{v\in V}\ \in\ \operatorname{STAB}(G).
$$

Here $\operatorname{STAB}(G)$ is the convex hull of the independent-set indicators.
In particular, for $\pi_v>0$, $p_v=\Pr(v\in f(X))$ and every $w\ge0$,

$$
\sum_v w_v\frac{2-\pi_v}{\pi_v}p_v^2\ \le\ \max_{S\text{ independent}}w(S).
$$

This proves both $(C)$ and its maximum-cardinality special case
$(C_{\max})$ through order seven. The earlier numerical search at order eight tested eight common probabilities.
[Definitions and support functions, §§0, 5, 9](../NOTES.md) · [Eight-vertex search](../search/NOTES.md)

## Facet census [exact computation]

Of the 996 connected graphs, 931 have every facet covered directly by the
inequalities in Corollary 4 of the antihole notes. The other 65 graphs account for 78 facet occurrences with
21 distinct weighted induced supports, up to relabeling. Eight spanning
subgraphs suffice for those 21. Direct checks on all 21 enumerate 797,636
generic rules in 291,389 facet-preserving symmetry classes and make 74,325
Bernstein bisections.
The empty graph satisfies the theorem. For a disconnected graph, restrict the
rule to each component using the other retentions as independent randomness.
The stable-set polytope of a disjoint union is the Cartesian product of the
component polytopes. [Restriction, Lemma 1a](../cmax/NOTES.md)

| Vertices | Connected graphs | All facets previously covered | Graphs requiring another facet | Additional facet occurrences |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 0 | 0 |
| 2 | 1 | 1 | 0 | 0 |
| 3 | 2 | 2 | 0 | 0 |
| 4 | 6 | 6 | 0 | 0 |
| 5 | 21 | 21 | 0 | 0 |
| 6 | 112 | 110 | 2 | 2 |
| 7 | 853 | 790 | 63 | 76 |

The graph generator adds one vertex with every possible neighbourhood to
each smaller isomorphism class and removes isomorphic copies by canonical
labeling. Every graph arises by adding back a deleted vertex.
The facet file has one line per connected graph. Each line gives its graph6
string and the rows `[w_0,...,w_{n-1},b,source]` of
$w\cdot x\le b$, including the coordinate lower bounds. There are 12,307
facets in total. [Graph generator](../search/graphs.py) · [All facets with their proof sources](logs/facets.jsonl) · [Counts and spanning transfers](logs/census.log)

**Completeness [proved].** Start the convex hull with zero and the unit
vectors. For each further independent-set indicator $z$, keep the facets
on whose inner side or plane $z$ lies. Each new facet is the convex hull of
$z$ and one of the old ridges separating a strictly visible facet from a strictly
inner facet. Indeed, the old vertices tight on a new supporting plane span
a face of dimension at least $n-2$, since adding one point raises dimension
by at most one. An old face of dimension $n-1$ gives a retained facet.
The two incident facet normals span the normal cone of a ridge. When $z$
increases the dimension of the ridge, at least one incident form is nonzero
at $z$. A positive combination of their forms then vanishes at $z$ exactly
when the two signs are opposite, giving the new plane. The intersection of two facets is
a ridge exactly when no third facet contains that intersection. The program
tests this using the tight old vertices, takes the indicated combination and
normalizes the integer row. It checks the final inequalities on *every*
independent set in rational arithmetic. For each row the tight indicators
have affine dimension $n-1$, checked by elimination over Fractions. Projection
onto a support of size $k$ has kernel dimension $n-k$, so the projected tight
indicators span at least $k-1$ dimensions. Their nonzero facet equation gives
the matching upper bound. [Facet generator](facets.py)

**Independent reverse check [exact computation].** Clip the unit cube by the
listed facets. Nonnegativity and the clique bounds put each coordinate in
$[0,1]$. At a cut, keep the old vertices on the inner side or plane, and
intersect each crossing edge with the cutting plane. These are all the new
vertices, since a point in the relative interior of an old face of dimension
at least two cannot become a vertex after one cut. The verifier recognizes an
edge by rank $n-1$ of the hyperplanes tight at both endpoints, using rational
elimination. It recovers precisely the 20,838 independent-set indicators
across the 996 graphs. [Reverse verifier](verify_facets.py)

## Reducing to weighted supports [proved]

For a facet supported on $U$, restriction preserves $\gamma_v$ for
$v\in U$. An independent set in $G[U]$ is also independent in any spanning
subgraph $H$ of $G[U]$. Thus a certificate for $w\cdot x\le b$ for all
rules on $H$ applies to $G$ when the embedding preserves the coefficients.
The audit identifies the following sources. [Lemma S and Corollary 4](../antihole/NOTES.md)

| Source | Test on the support |
|---|---|
| `nonneg`, `clique` | Coordinate nonnegativity, or a clique with coefficient one and bound one |
| `C5`, `C7` | Unit weights, a spanning cycle of length five or seven and bound two or three respectively |
| `A7` | Seven unit weights, bound two and all missing edges contained in one seven-cycle |
| `W6` | Bound two, a universal vertex of weight two, and a spanning five-cycle on the five unit-weight vertices |
| A graph6 string with weights and bound | The corresponding new certificate on a weight-preserving spanning subgraph |

To group the remaining facets, sort vertices by coefficient and degree,
try all orders inside equal groups and take the least adjacency tuple.
To certify spanning containment, try bijections inside equal coefficient
classes and test every edge. The census lists all 21 supports, their
multiplicities and the eight sources. These eight are minimal among the 21
under coefficient-preserving spanning containment. Their certificates cover
205,428 rules in 30,012 symmetry classes. [Census and support tests](logs/census.log) · [Direct results for all 21 supports, with timings](logs/certificates.log)

| graph6 | Coefficients in vertex order | Bound | Rules | Classes | Bisections |
|---|---|---:|---:|---:|---:|
| `EqKw` | 1,1,1,1,1,1 | 2 | 1,180 | 295 | 94 |
| `FCS~?` | 1,1,1,1,1,1,2 | 3 | 14,682 | 2,447 | 284 |
| `FtPHw` | 1,1,1,1,1,1,1 | 2 | 15,144 | 1,893 | 1,183 |
| `FqKxw` | 1,1,1,1,1,1,1 | 2 | 13,008 | 1,084 | 469 |
| `FqSxw` | 1,1,1,1,1,1,1 | 2 | 24,424 | 3,053 | 1,714 |
| `FsXXw` | 1,1,1,1,2,2,2 | 3 | 73,626 | 12,271 | 6,470 |
| `FqK~w` | 1,1,1,1,1,1,2 | 2 | 29,004 | 7,251 | 2,231 |
| `FqN~w` | 1,1,1,1,1,2,2 | 2 | 34,360 | 1,718 | 279 |

For example, subdivide each of the three edges from one vertex $h$ of
$K_4$ once. The other three original vertices form a triangle. The inequality
is $2x_h+\sum_{v\ne h}x_v\le3$. A stable set containing $h$ can use one
triangle vertex at most. A stable set omitting $h$ can use at most one from
each of the three disjoint edges pairing a triangle vertex with its subdivision
vertex. In the census this graph has code `FCS~?`. The marginal inequality
on this support required 14,682 generic rules, 2,447 symmetry classes and
284 box bisections. [Certificate log](logs/certificates.log)

## Enumerating every rule needed for a facet [proved]

Fix a positive weight vector $a$ whose subset sums are distinct. On each
retained set $X$, write $F(X)$ for its unique maximum-$a$-weight stable
set. For each facet it suffices to check these rules. Indeed, at interior
retentions the marginal vectors satisfying its inequality form a closed convex
downward-closed ellipsoid in the positive orthant. A generic positive linear
objective on the polytope of rule marginals is maximized by $F$, pointwise
on every $X$. Separation and density of generic objectives put every rule
marginal in the ellipsoid. Randomized rules are included. The polynomial
formulation of the theorem extends each fixed rule's inequality to the boundary
by continuity. [Weighted support-function lemma and boundary argument](../antihole/NOTES.md#1-two-lemmas-proved)

The enumerator represents each retained set by a bitmask and visits its
proper subsets first. An independent mask is its own winner. On a disconnected mask the
component winners are united. On another mask pick a vertex $v$. The only
two candidates are

$$
L=F(X\setminus\{v\}),\qquad R=\{v\}\cup F(X\setminus N[v]).
$$

If $L\cup R\subsetneq X$, its already computed winner is the winner on $X$,
since it contains both candidates. Otherwise compare $a(L)-a(R)$ on the
cone of weights that produced the choices so far. Intersect the nonnegative
orthant successively with the winning halfspaces, retaining cones
with nonempty interior. The signs on the extreme rays decide whether the
winner is forced or both open branches occur.

At a genuine cut, the new extreme rays are the old rays on the relevant side
together with intersections of the cutting plane with crossing two-dimensional
faces. Two old rays span such a face exactly when no third extreme ray is
tight on all their common active inequalities. This tests the minimal face
containing the pair. If the cutting form has values $s>0$ on $p$ and
$t<0$ on $q$, the new ray is generated by $(-t)p+s q$. The program
stores primitive integer rays. The branches exhaust the generic weights and
branches that first differ at $X$ give different rules on $X$.

Only automorphisms preserving the facet coefficients identify rules. For each
orbit the sum of the cone's extremal generators gives a positive integer
interior witness $a$. Replacing $a_i$ by $2^n a_i+2^i$ gives distinct
subset sums and preserves every strict comparison. A separate take-or-omit
calculation checks the winner at every retained set using that witness.
The enumerator also checks that the orbit sizes sum to the total number of
leaves. [Cone enumerator](cones.py)

## The whole retention box [proved]

Put $\operatorname{pv}(Y)=\{v:v\in F(Y\cup\{v\})\}$.
For $e\in\{0,1,2\}^V$, let $I=\{v:e_v=2\}$, $D=\{v:e_v=1\}$ and
$R=I\cup D$. The tensor Bernstein coefficient with index $e$ of the slack
$b-\sum_v w_v\pi_v(2-\pi_v)\gamma_v^2$ is

$$
 b-2^{-|D|}\sum_{S\subseteq D}
 w\bigl(R\cap\operatorname{pv}(I\cup S)
           \cap\operatorname{pv}(I\cup(D\setminus S))\bigr).
$$

Here $w(T)=\sum_{v\in T}w_v$. This is the product rule for two
multilinear Bernstein forms. The coefficients of $\pi_v(2-\pi_v)$ on its
own axis are $(0,1,1)$. Nonnegative coefficients certify a nonnegative
slack everywhere on their box. [Split-average identity, §2](../antihole/NOTES.md)

If a coefficient is negative, the checker bisects along a middle index of a
most-negative coefficient and checks both children. For a column of three
numerators $(A,B,C)$ on that axis, the children have numerators
$(4A,2(A+B),A+2B+C)$ and $(A+2B+C,2(B+C),4C)$, with four times the old
denominator. All signs therefore have exact rational values. The implementation
uses integer sums, promoting to arbitrary precision before overflow. On three
representatives per support it compares every coefficient with an independent
tensor-product construction in Fractions and checks the polynomial against a
direct evaluation at a rational interior point. [Dyadic verifier](bernstein.py) · [Tensor-product check](../antihole/bern_fast.py)

## Reproduction [exact computation]

From this directory, run the following with Python 3.12 and NumPy
installed locally. Two full replays on the shared host took 10.5 and 12.3 minutes.

```sh
python3 -B run.py --output /tmp/erdos530-exact7
```

The output directory contains the census, the per-graph facet data and the
per-support certificate log. Rule lists are regenerated in a temporary
directory. Each `verified` row records the rule count, orbit count,
bisections across those orbits, wall time, and SHA-256 of the sorted orbit
representatives. All counts and hashes are deterministic. The published
5-wheel and 7-antihole lists are reproduced byte for byte with 2,070 and
123,060 rules respectively. With their bounds tightened to $19/10$, the
checker exits with status 1 for each control and returns witnesses of value
$2$, confirmed by direct rational evaluation. [Replay](run.py) · [Certificate log](logs/certificates.log)

A single support can be replayed by graph6 string, coefficients in vertex
order and right-hand side.

```sh
python3 -B ../antihole/enum_fast.py 'g6:FCS~?:1,1,1,1,1,1,2:3' /tmp/fcs-rules.json --cones
python3 -B ../antihole/bern_fast.py 'g6:FCS~?:1,1,1,1,1,1,2:3' /tmp/fcs-rules.json --dyadic --crosscheck
```

The upper-bound program for Erdős #530 needs the marginal inequality on
terminal graphs of unbounded order. That case is open. Phal and Gemini proved
an asymptotic upper coefficient below one for the Sidon-set problem.
Bailleul and Riblet proved a lower coefficient of $1/(3\sqrt3)$.
The October sidon-palomar report gives the earliest proof of $2/(3\sqrt3)$
in the supplied papers, and Park later proved the same lower coefficient.
[Roadmap](../../ROADMAP.md) · [Phal–Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
