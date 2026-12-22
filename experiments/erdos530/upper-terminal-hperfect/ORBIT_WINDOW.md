# A linear orbit window with one five-wheel (Erdős #530, P8e)

**[paper proof]** The factor $Nw^*\nu$ in [SIGFOLD §5](SIGFOLD.md) can be
$\Theta(m)$ with $N=\nu_{\rm nhp}=\tau_{\rm nhp}=1$ and maximum degree five.
This holds for actual lexicographic last-refinement outputs under either
threshold table. Every live vertex has a neighbour, every edge has a record
witness, and the large window is the one the greedy cover actually selects.
Thus even with one signature, $m,L,\Delta$ alone give no uniform $o(m)$ bound
on the number of live sites in its window.

## A scale-dependent upper bound [paper proof]

Use SIGFOLD's definitions, with $g=g_\sigma>0$ and $b=B_\sigma/g$.
This is an integer because $g$ divides every translation length and every
difference of reflection parameters. A window in an occurring orbit splits
into at most $t$ pieces. Take $t=1$ for translations only. With reflections
take $t=2$ times the number of distinct residue classes in
$\{x_0,s_1-x_0\}\bmod g$. Split at the centre of the fold, assigning the
centre to just one side. Within each piece, all sites are in a single residue
class and a half-open interval of length $B_\sigma$. Its positive gaps belong
to $g,2g,\ldots,(b-1)g$.

Let $\mu$ bound the number of unordered **live nonedge pairs** of each of
these gaps in the whole graph (zero suffices if $b=1$). For $z$ live sites
in a window and $a=t(\Delta+1)$,
$$
 z\le\min\left\{|U|,\ tb,\
 \left\lfloor\frac{a+\sqrt{a^2+8t\mu(b-1)}}{2}\right\rfloor\right\}. \tag{1}
$$
Indeed, if the sizes of the disjoint pieces are $z_i$, there are
$\sum_i\binom{z_i}{2}\ge(z^2/t-z)/2$ within-piece pairs. At most
$z\Delta/2$ are graph edges. Across **all** pieces, the remaining pairs
have at most $b-1$ gaps and total at most $\mu(b-1)$. The quadratic
inequality gives (1).

Here are two choices of $\mu$.

- With just (T1) and (T3), take $2(2\Delta+1)J$, where $J$ is the
  nonzero-difference multiplicity bound for independent sets. At one gap
  the nonedges form disjoint paths, hence split into two matchings. In a
  matching of size $k$, each pair has a graph edge to at most $2\Delta$ other
  pairs. Greedy selection keeps at least $k/(2\Delta+1)$ pairs whose union
  is independent. All give the same positive difference there.
- For a terminal run take $\mu=2C$ with
  $C=T_4+2\Delta+2(T_3-1)$, or $C=T_4+2\Delta$ when no triples are
  stored at termination. Here $T_3,T_4$ denote rule cutoffs. For either of
  the two matchings at a gap, fix one of its nonedge pairs $P$. Every other
  pair gives a distinct additive four-set through $P$. At most $2\Delta$
  other pairs have an edge to $P$. Among the remaining four-sets, at most
  $T_4-1$ are active, and each inactive one needs a still-stored triple
  meeting $P$ and the other pair. Those triples are distinct and at most
  $2(T_3-1)$ in number. Including $P$ gives the cap $C$. This is the
  matching argument of [BARRIER §2](../upper-marginal-sharp/terminal/BARRIER.md),
  which uses only equal gaps, disjointness and nonedges at this step.

Put $b_* = \max_\sigma B_\sigma/g_\sigma$ over the signatures that occur.
On both threshold tables $C=O(L^2)$ and $\Delta<L$, so
$w^*=O(L(1+\sqrt{b_*}))$. For example, bounded $N\nu$ and
$b_*=o(m^{7/4})$ suffice for $Nw^*\nu=o(m)$ at $L=\lceil m^{1/8}\rceil$.
The construction below has $b_*=\Theta(m^2)$.

## The host [paper proof]

Fix a sufficiently large integer $L$, put $m=L^8$, $M=m^2$ and
$H=\lfloor M/4\rfloor$. Let $T$ be the rule-4 cutoff, $L^2$ or $16L^2$.
We use a single wheel with helper pairs as in the earlier one-wheel
construction. Marking one pair per length as in DENSITY lets a single
rule-4 Yes create a matching in the middle of the wheel's window.
[One-wheel construction, §3](../upper-marginal-sharp/terminal/NOTES.md)
· [DENSITY](../upper-marginal-sharp/terminal/DENSITY.md)

For an odd prime $q$ write $e_q(i)=2qi+(i^2\bmod q)$, $0\le i<q$.
These block positions are Sidon including doubles. Equality of sums
first gives the same index sum by division by $2q$, then the same sum of
squares modulo $q$. The products agree modulo $q$, so the two unordered
pairs of roots over the field agree. Consecutive positions differ by
at least $q+1$.

1. Use offsets $D=(0,1,3,7,15,31)$ in wheel order, with the hub last. Its
   positive differences are distinct, since $2^j-2^i=2^i(2^{j-i}-1)$
   determines both indices. Let $q$ be the least prime at least $10T+1$.
   Use $10T+1$ starts $s_i=1+63e_q(i)$, $0\le i\le10T$. The first ten
   blocks are marked pairs, one per wheel edge. The next is the wheel,
   and the remaining blocks are $T-1$ helper pairs for each wheel edge.
   For an edge with indices $i<j$ its pair at start $s$ has sites
   $s,s+D_j-D_i$. The wheel has sites $s_{10}+D_i$.
2. Move the hub and the upper endpoint of every spoke pair up by $3H$.
   All gadget sites now have band digit $0$ or $3$ and low part at most
   $W=s_{10T}+31=O(T^2)=O(m^{1/2})$, by Bertrand's postulate.
3. Let $p$ be the least prime at least $\lceil m/32\rceil$, and
   $h=1+\lfloor W/p\rfloor$. For $i=0,h,2h,\ldots<p$ add the middle
   pair $\{H+3e_p(i),H+3e_p(i)+1\}$. Write $P$ for the number of these
   pairs. Eventually $h=1$ and $P=p=\Theta(m)$. The stride also makes
   the construction usable at small $L$. The target consists of both
   sites of each marked pair and the lower site of each middle pair.

**Additive relations.** The low parts in all bands are bounded by
$\max(W,6p^2+1)<H/2$ for large $L$, since $p\le 2\lceil m/32\rceil$.
All sites are in $[1,M]$. A common shift by $M-\max C$ of the entire
host $C$ also gives a realization with largest site exactly $M$.
Equality of two sums preserves the band-digit
sum and then the unordered pair of band digits, because $\{0,1,3\}$ is
Sidon. In the gadget alone, erasing the band digits also preserves any
equality. The low sums of original offsets are at most $62$.
Removing the common shift and dividing by $63$ therefore shows that
the two unordered block-index pairs agree. Each individual block is
Sidon. A nontrivial equality must form a rectangle, using two sites in
each of two blocks, at the same internal length. Every gadget pair meant
to match still does so after the move, because the upper endpoint moves
in precisely the spoke rows and at the hub.

Within the middle band, division by three separates the offset sum
($0,1,2$) from the sum of the Sidon positions. Its four-sets are exactly
rectangles of two unit pairs. In a mixed equality there must be one middle
site and one gadget site on each side, and both gadget sites must be in
the same band. Their distance is at most $W$. Different middle rows are
farther apart than $W$ since their starts differ by at least $3ph$ and
$ph>W$. Thus the two middle sites must be the unit
pair of one row, matched by a gadget pair of gap one. The only such
gadget pairs are within blocks, since consecutive block starts differ
by more than $32$. This also proves that there is no nonconstant
three-term progression. A doubled summand forces one band and then one
block, each of which is Sidon.

Consequently **every four-set consists of two complete equal-length
pairs in two different blocks**, and every such choice gives a four-set.
The target is Sidon. Only marked blocks contribute two target sites to
a rectangle, and the ten marked lengths are distinct.

## The transcript and terminal properties [paper proof]

For each of nine edge lengths there are $T+1$ eligible internal pairs of
that length initially, counting its mark, the wheel edge and $T-1$
helpers. For the unit length there are $T+1+P$ pairs. Each such pair
is in all the rectangles with the other pairs of its length, hence has
load at least $T$. A specified cross-block pair belongs to at most five
rectangles. At least one of its blocks has size two, fixing its other
endpoint, and the other block has size at most six. All remaining internal
pairs have load zero.

In the lexicographic order the lower endpoint of every mark precedes the
lower endpoints in the wheel, helpers and middle band. A rule-4 Yes
therefore removes its mark and inserts an edge on every other pair of that
length. This deactivates precisely that length's rectangles. No triple
is ever created, and throughout the run degrees are at most five, below
$L$. Rule 4 takes precedence over rule 5. After ten Yes answers every
rectangle has been deactivated and the algorithm stops. The graph is
one $W_5$ and a matching on all remaining vertices.

For clarity, the following checks use the bounds of
[terminal/NOTES §1](../upper-marginal-sharp/terminal/NOTES.md) for the
entire asymptotic construction.

- **(T0), (T1), (T5).** The host has $n=6+20T+2P=O(m)$ sites,
  $n\le24m$ for large $L$, $|U|=n-20$ and $|F|=20\le12n/L$.
  The maximum degree is $5<L$. The recorded pair for each edge has its
  positive difference. For a wheel edge it is also the unique available
  record relation. An equality with two record sites would be one of the
  rectangles above, so those record sites comprise the mark in that length
  class. Disjoint equal-length pairs have different sums.
- **(T2), (T2′), (T3).** Every surviving four-set contains two disjoint
  graph edges, so the edge-free count is zero. Only the $|U|$ diagonal
  ordered progressions remain. Every independent set is Sidon, giving
  difference excess zero, positive-difference multiplicity at most one
  and ordered-sum multiplicity at most two.
- **(T4).** Discard from $S\times(U\setminus S)$ the incidences that are
  graph edges, at most $10T+P=O(m)$, within the stated deletion allowance.
  A remaining cross distance cannot equal a distance in $S$. A shared
  endpoint would force a progression, and four distinct endpoints would
  put three vertices of $S$ in a rectangle with two disjoint graph edges.
  The global multiplicity *among nonedges* at each positive distance is at
  most two. Indeed, repeated pairs at that distance are disjoint by the
  progression check. An internal nonedge is a wheel nonedge and has no
  matching internal length in another block. If one pair goes between
  two blocks, every partner must go between the same two blocks, by the
  rectangle classification. At least one of those blocks has only two
  sites, so disjointness bounds the number of pairs by two.

The wheel is minimally non-h-perfect. The point $2/5$ on the rim and $1/5$
at the hub satisfies the clique and odd-hole rows. With rim weights one and
hub weight two its value is $12/5$, above the stable-set maximum two.
Deleting the hub leaves $C_5$, whose edge and odd-hole rows describe its
stable-set polytope. Deleting a rim vertex leaves a chordal fan. Matching
components are h-perfect. The wheel is therefore the unique atom, so
$N=\nu_{\rm nhp}=\tau_{\rm nhp}=1$.

All its maps are translations. They include the rim step $1$ and the
spoke step $3H+31$, giving $g=1$, $B=3H+31$ and $f(x)=x$. At the wheel
maximum $r=s_{10}+3H+31$, the greedy window is $(s_{10},r]$, containing
**both endpoints of every middle pair**. Eventually $2P=2p\ge m/16$, so $m/16\le w^*\le |U|=O(m)$.
Every middle vertex even carries the unit-step label of the atom.
Restricting the window to the wheel's connected component would leave at
most six sites.

**[open]** Reachability of this host from $[M]$ through the preceding
reductions is a separate question. The example prevents a general
$o(m)$ estimate for the raw product at the last refinement. The deletion
number itself equals one here. [ORBIT_REACH](ORBIT_REACH.md) extends
BOUND §4 to all widths. It gives $w^*=o(m)$ on full-chain outputs only when
every $B_\sigma=o(m^{7/4})$, so it is vacuous at this host's
$B_\sigma\approx3M/4$, and the failing step is the edge term of BOUND (1)
[paper proof]. Any realization must carry all but $O(m^{7/8})$ middle unit
pairs as edges of the preceding output. One unit record Yes supplies
such a matching, so reachability stays **[open]**.

## Larger replays [exact computation]

The [checker](orbit_window.py) uses the accepted refiner, host builders,
atom enumerator and SIGFOLD cover. The last two columns show the maxima
of the geometric cap $tb$ and of the quadratic cap in (1) before capping
by $|U|$. All terminal rows use the ordinary table and have no stored
triples. Their quadratic column uses $\mu=2(T_4+2\Delta)$. The EP
rows use the measured peak nonedge multiplicity on the relevant gaps.

| Host or family | Live sites | Members | $N$ | $w^*$ | $\nu$ | $Nw^*\nu$ | Geometric cap | Quadratic cap |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| DENSITY wheels, $L=8$, one pool | 384 | 64 | 1 | 5 | 64 | 320 | 31 | 97 |
| DENSITY wheels, $L=7$, two pools, helpers | 616 | 96 | 2 | 5 | 96 | 960 | 31 | 87 |
| BARRIER S1, $L=7$, one pool, helpers | 458 | 192 | 4 | 8 | 48 | 1,536 | 252 | 241 |
| EP $[1,37]$, cap 10 | 37 | 171 | 2 | 22 | 2 | 88 | 22 | 44 |
| EP $[1,46]$, cap 10 | 46 | 171 | 2 | 28 | 2 | 112 | 28 | 54 |
| EP2 $M(9,9)$, routed family | 1,667 | 4,764 | 1 | 94 | 1 | 94 | 346 | 802 |
| Middle pairs and one wheel, $L=6$ | 1,038 | 1 | 1 | 862 | 1 | 862 | 2,115,832,430,623 | 19,731,023 |

The $L=6$ construction uses 166 middle pairs, 26,497 initial four-sets and
ten rule-4 Yes answers. Its greedy window contains 862 sites. On this row
the $|U|$ cap is the strongest of (1)'s three terms. The checker enumerates
the surviving four-sets, verifies two disjoint edges in each, excludes
nontrivial progressions and checks the nonedge gap multiplicities used for
(T4).

For the other terminal rows, the checker verifies the Sidon-target host
construction, record, site and span bounds, final edge sets and every
(T5) origin. The remaining (T0)–(T4) implications for these ordinary
refinements with $n\le24m$ are the termination estimates of
[upper-slope §1](../upper-slope/NOTES.md). The wheels are the whole
minimal family of their hosts. In BARRIER's S1 row, each block has four
minimal obstructions. Keeping all seven cyclic fibres and doubling just
one gives type M15. Omitting an entire fibre leaves a blow-up of paths by
cliques, hence a chordal graph. Keeping one site of every fibre leaves
$C_7$. The four M15 copies in one block intersect, and different blocks
are disjoint. This gives packing 48. [S1 and M15](../upper-marginal-sharp/terminal/REALIZE.md)
· [BARRIER's original row](../upper-marginal-sharp/terminal/BARRIER.md)

The EP intervals use all induced odd-$K_4$ subdivisions of at most ten
vertices, including the ones with triangles. Their packing numbers come
from exhaustive disjoint-subfamily search. The EP2 number concerns its
specified routed family. The checker verifies that the base sets have
packing one, so their nonempty lifts also have packing one. These are
family statistics on the specified hosts. Their realization by the
terminal refiner is **[open]**. [EP](EP.md) · [EP2](EP2.md) · [EP3](EP3.md)

## Reproduction [exact computation]

From this directory run

```sh
python3 -IB orbit_window.py > /tmp/erdos530-orbit-window.log
cmp orbit_window.log /tmp/erdos530-orbit-window.log
```

The small pilot (one $L=6$ wheel pool, EP $[1,19]$ at cap ten and EP2
$M(3,3)$) took 0.77 s and 72,420 KiB peak RSS. The final full replay
took 121.21 s wall time and 224,704 KiB peak RSS on the shared machine
(GNU time). It reproduced the complete log byte for byte.
[Deterministic output](orbit_window.log)

## Literature scope [paper proof]

The problem-level context is the strict upper bound below $\sqrt N$ of
Phal and Gemini. On the lower side, Bailleul–Riblet prove the coefficient
$1/(3\sqrt3)$. The 3 October 2026 sidon-palomar report is the earliest
proof of $2/(3\sqrt3)$ in the supplied copies, and Park also proves that
coefficient. The orbit-window statements above concern the swarm's
refinement step. Literature checking was limited to the supplied offline
copies. [Phal–Gemini, Formal Conjectures PR 8984](https://github.com/google-deepmind/formal-conjectures/pull/8984)
· [Bailleul–Riblet](https://arxiv.org/abs/2605.03181)
· [sidon-palomar report](https://github.com/xinjiegit/sidon-palomar/blob/main/docs/research-report.tex)
· [Park](https://doi.org/10.5281/zenodo.24528338)
