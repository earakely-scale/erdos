# MOBTERM_LK43 — Gluing across a nonedge gives τ_nhp(F) ≤ 52

Erdős #530, BOUND P9cg (t-ff5feac196).
[Checker](mobterm_lk43.py) · [Log](mobterm_lk43.log)

**[Paper proof + exact computation]** For the $L=10$ final graph $F$ of
[LK16](MOBTERM_LK16.md), deleting **52 sites** leaves an h-perfect graph.
[LK42 §3](MOBTERM_LK42.md) used 64. The new certificate replaces four
parts of that deletion set. One replacement uses a nonadjacent pair as
separator. Its two sides have 14 and 2,260 vertices.

## 1. A two-vertex cut [paper proof]

Write $G=A\cup B$ for two induced subgraphs of a finite simple graph
with exactly two common vertices $u,v$, nonadjacent. Every edge belongs
to a side. Write $A_k$ for $A$ with a new $u$–$v$ path of **$k$ edges**,
with no other neighbours for its internal vertices. Define $B_k$ likewise.

**Rule.** If $A_2,A_3,B_2,B_3$ are h-perfect, then $G$ is h-perfect.

**Lean (P9dx):** this four-test rule is Lean-checked in [`ErdosSwarm/Erdos530TwoCut.lean`](../../../ErdosSwarm/Erdos530TwoCut.lean) (`HPerfect.of_two_cut`); the sharper necessary and sufficient form below stays on paper.

In fact the following conditions are necessary and sufficient.

1. Both sides are h-perfect.
2. For each induced $u$–$v$ path in $A$, require $B_2$ if its length is
   even and $B_3$ if odd. Impose the same requirements with $A,B$ exchanged.

The four tests in the rule imply condition 1 by heredity. The path condition saves
work when one side has just one parity, as in both applications below.

### Marginal intervals

HSTAB consists of nonnegative vectors with $x(K)\le1$ for every clique
(including singletons) and $x(C)\le (|C|-1)/2$ for every odd cycle.
Here $x(S)$ sums the coordinates in $S$. Odd holes suffice in addition
to cliques. A chord gives a shorter odd cycle, and the omitted vertices
pair off along the remaining path, so induction and edge rows give the
original row. STAB consists of the marginals of random stable sets.
A graph is h-perfect if these polytopes agree. This property passes to
induced subgraphs by extending a vector by zeros (an odd cycle missing
a vertex is covered on the other vertices by a matching) and restricting
a realizing distribution.

Fix $x\in\mathrm{HSTAB}(G)$. On an h-perfect side $A$, let $I_A$ be the
possible $t=\Pr(u,v\text{ both selected})$ for stable sets realizing
$x|_A$. This is a nonempty compact interval by linear projection of a
closed slice of the probability simplex. Put
$$m=\max(0,x_u+x_v-1),\qquad M=\min(x_u,x_v).$$
The probabilities on the cut are $t,x_u-t,x_v-t,1-x_u-x_v+t$ for
both, just $u$, just $v$, neither. In particular $m\le t\le M$.
A common $t$ lets us sample this law once, then sample both sets
conditionally on the outcome (only positive masses matter). Their
union is stable and realizes $x$, as in [LK41 §2](MOBTERM_LK41.md).

For induced $u$–$v$ paths $P$ in $A$ with interior $P^\circ$, set
$$
L_A=\max\big(\{m\}\cup\{x(P)-r: |E(P)|=2r\}\big),\qquad
U_A=\min\big(\{M\}\cup\{r-x(P^\circ): |E(P)|=2r+1\}\big).
$$
Then $I_A\subseteq[L_A,U_A]$. On the even path selecting $r+1$ vertices
requires both ends. On the odd path at most $r$ interior vertices can
be selected, and at most $r-1$ if both ends are selected. Take expectations.

* If $A_3$ is h-perfect then $\min I_A=L_A$. On $u$–$b$–$c$–$v$
  assign nonnegative $x_b,x_c$ of sum $1-L_A$ bounded by $1-x_u,1-x_v$
  respectively. This is possible since $m\le L_A\le M$. This gives all
  new clique rows. Every new odd hole uses this path and an induced even
  path $P$ of length $2r$ in $A$. Its row is
  $x(P)+1-L_A\le r+1$. Hence the extension is realizable. Selecting $b$
  or $c$ has probability $1-L_A$ and excludes selecting both ends,
  giving $t\le L_A$.
* If $A_2$ is h-perfect then $\max I_A=U_A$. On $u$–$a$–$v$ put
  $x_a=1-x_u-x_v+U_A$. Nonnegativity and both edge rows follow from
  $m\le U_A\le M$. For an induced odd path of length $2r+1$ the new
  odd-hole row is $1+U_A+x(P^\circ)\le r+1$. In a realization, selecting
  $a$ excludes either end, so $x_a\le1-x_u-x_v+t$ and $t\ge U_A$.

### Crossing the cut

Always $L_A\le U_B$. The comparisons with $m,M$ follow from the
nonempty intervals. For an even path $P$ of length $2r$ in $A$ and an
odd path $Q$ of length $2s+1$ in $B$, the odd cycle $P\cup Q$ gives
$$x(P)+x(Q^\circ)\le r+s.$$
This is exactly the remaining comparison. Interchanging sides gives
$L_B\le U_A$. With all four augmentations certified these comparisons
prove the rule.

For the sharper test, consider $\min I_A\le\max I_B$. If $A$ has an
induced even path and $B$ an induced odd one, condition 2 supplies
$B_2,A_3$, so the same proof works. Two elementary observations cover
the missing parities.

* Without an induced even path in $A$, $\min I_A=m$. Otherwise a
  minimizing distribution gives positive mass both to a set containing
  both ends and to one containing neither. In the bipartite graph on
  their symmetric difference, a shortest path between the ends would
  be induced and even. So they lie in different components. Exchange
  the component of $u$ between the sets on equal positive masses. This
  preserves stability (common vertices have no neighbours in the
  difference) and marginals, and decreases $t$.
* Without an induced odd path in $B$, $\max I_B=M$. Otherwise the
  maximizing distribution has positive mass on both single-end
  outcomes. The same exchange increases $t$, since a shortest path
  between the ends in the difference would now be induced and odd.

Each case gives the desired comparison. Reverse the sides for the other
one. Thus $I_A\cap I_B\ne\varnothing$, proving sufficiency.

For necessity, if $G$ is h-perfect and $A$ supplies an induced path of
length $k$, then $B_k$ is induced in $G$. For $k\ge4$, h-perfection of
$B_k$ implies that of $B_{k-2}$. To lift an HSTAB point of the shorter
graph, replace one internal vertex of value $p$ by three successive
vertices of values $p,1-p,p$. Edge rows hold, and every cycle using the
three vertices gains two edges and one unit of mass. The new vertices
are in no triangle. Thus the lifted point is realizable. Both new
internal edges are tight, forcing the two outer copies to agree almost
surely. Replacing the triple by their common indicator realizes the
shorter point. Iteration gives the required $B_2$ or $B_3$, and likewise
for $A$. ∎

## 2. The two cuts [exact computation]

Let $T$ be the 66 sites of [LK32](MOBTERM_LK32.md). The checker rebuilds
$F$ (2,403 sites, 3,077 edges) and certifies the base
$F-(T\setminus\{-24513\})$ from [LK42 §2](MOBTERM_LK42.md). Of 384 pieces
after splitting blocks along cliques, 365 are cliques, 11 are bipartite,
two are almost bipartite and five pass [LK30](MOBTERM_LK30.md)'s exact
HSTAB test. The last is the 39-site piece. The script checks the hypotheses
of LK42's edge lemma there, including its rotation system. We use that
lemma with its cited theorem and the gluing arguments of
[LK33 §2](MOBTERM_LK33.md).

For each cut, call the small side $A$ and the outside $O$. The checker
tests both $A_2$ and $A_3$, enumerates **all** induced paths in $A$
between the ends, and exhibits the required augmentation of $O$ inside
the base as an induced subgraph. In particular $O$ itself is h-perfect.

| Graph | Cut | Sites in $A$ | Sites in $O$ | Stable sets of $A_2$ | Stable sets of $A_3$ |
|---|---|---:|---:|---:|---:|
| LK41, $F-(T\setminus\{20909\})$ | 22628, 23774 | 9 | 2,331 | 46 | 75 |
| After the clique splits in §3 | 23010, 23392 | 14 | 2,260 | 173 | 274 |

* **LK41.** The two paths have interiors $(20909,20336)$ and
  $(22055,20336)$. Both have odd length. The second exhibits $O_3$.
* **New cut.** The two paths have single internal vertices 22628 and
  23201. Both have even length. The first exhibits $O_2$. Here
  $A$ consists of the cut and the twelve sites
  20527, 20718, 20909, 21482, 21673, 21864, 22055, 22246, 22437,
  22628, 22819, 23201. None of those twelve has a neighbour outside $A$.

In both rows §1 now proves h-perfection.

## 3. Four replacements [paper proof + exact computation]

Start from $T_{64}=T\setminus\{-24513,20909\}$ of LK42. First restore
21864, 22246, 22437, 22819 and delete 20336. This creates the small
side of the new cut. In each of the three rows below replace **all**
deletions in the indicated region with the displayed sites. Each region
consists of sites of $F$ in the inclusive interval with the specified
residue modulo 191.

| Residue | Interval | Count | New deletions |
|---:|---|---|---|
| 72 | 12678–21273 | 16 → 13 | 14397, 14588, 15352, 15543, 15734, 15925, 16498, 16689, 18026, 18217, 20127, 20509, 21082 |
| 99 | 12323–21682 | 11 → 8 | 12705, 12896, 14806, 14997, 17098, 18053, 21300, 21682 |
| 108 | 13287–20545 | 14 → 11 | 14433, 14624, 16152, 16534, 16725, 16916, 17871, 18062, 19590, 19972, 20545 |

The result is $T_{52}$, listed in full in the log. The remainder has
2,351 sites and 2,836 edges. For each component $C$ within a surviving
region, retain in the outside graph every site of $C$ with a neighbour
outside $C$. These retained sites form a clique, and no edge crosses from
the removed interior to the rest off that clique.

| Residue | Component sizes | Retained cliques in the same order |
|---:|---|---|
| 72 | 9, 22, 1 | $\{12678\}$, $\{16116,19554\}$, $\{21273\}$ |
| 99 | 25 | $\{12323\}$ |
| 108 | 28 | $\{13287\}$ |

The singleton stays in place. The other four components pass exact
tests after splitting into blocks and then along clique cutsets. The log
groups final pieces by (sites, edges, stable sets). The largest has
12 sites, 23 edges and 127 stable sets. This leaves
$2351-8-20-24-27=2272$ sites, exactly the second graph of §2.
By §2 and gluing the certified components back along their cliques,
$F-T_{52}$ is h-perfect. Hence **$\tau_{\rm nhp}(F)\le52$**. ∎

**Search [evidence].** I examined which sites in a short stretch of a
residue class have neighbours outside it. In residue 90 deleting 20336
leaves a two-vertex boundary. In the other three regions I tried local
deletions favouring small pieces after clique splits, including greedy
search with several candidates retained and random exchanges at fixed
size. These searches only suggested the four replacements. The check
uses the sets directly. Optimality is **[open]**. No lower bound follows
from the search.

## 4. Checks and scope

The new small-graph tests feed maximal cliques and all odd holes to
LK30's integer double description. For each positive result the script
compares the resulting rays with **every** stable-set indicator
(homogenizing coordinate 1) by independent subset enumeration.
The controls exercise all four tests on two paths of each parity.
They also reject the odd wheel $W_5$ and the graph obtained by replacing
one rim edge by a path of length five. In the latter graph the two sides
at the old ends are h-perfect individually, but adding a length-three
path to the fan produces a fractional vertex. The script also checks
the full subdivided wheel directly.

Run from this directory with NumPy and SciPy available for the unchanged
imports. Assertions are mandatory. No solver is used in the check.

```sh
python3 -IB mobterm_lk43.py | cmp - mobterm_lk43.log
```

Generating the log took 84.06 s wall time, with peak RSS 1,296,128 KiB
(`/usr/bin/time -v`). Timing goes to stderr.

This is a finite graph result. There are no Lean changes or changes to
the asymptotic Sidon bounds. For background see Phal–Gemini (Formal
Conjectures PR #8984) for the upper bound, and Bailleul–Riblet
(arXiv:2605.03181), the 3 October 2026 xinjiegit/sidon-palomar report
and Park (Zenodo 10.5281/zenodo.24528338) for lower bounds. The October
report is the earliest proof of the $2/(3\sqrt3)$ coefficient in the
available references.
