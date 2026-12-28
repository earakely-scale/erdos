# Heavy paths with a light closing edge in Erdős #530

BOUND P9ep, task t-656eb4ffda. This continues [LARGE_LEAF](LARGE_LEAF.md) §§4–7.

**[paper proof]** Almost every vertex can be the **middle** of such a path, even in the output of the final refiner on an explicit host. Yet the minimum number of deletions that make the heavy graph a union of cliques in this example is only $(1+o(1))n/L$. The paths share endpoints. Counting participating vertices can therefore give a very different answer from counting disjoint paths.

**[paper proof]** The light labels contribute $o(m^2)$ to the square sum. For two heavy steps the proposed deletion constant 153 works, and counting distinct endpoint labels improves it to $119/2$. This forces adjacency in the original graph. Whether the components left by a small deletion always span cliques there remains **[open]**. No unconditional bound for #530 changes.

## 1. Setting and light labels

**[cited]** We use the real-set Sidon problem and the convention allowing repeated summands of Phal and Gemini, *An Upper Bound Below $\sqrt{N}$ for Guaranteed Sidon Subsets of $N$-Element Sets*, §1 (offline paper, Formal Conjectures PR #8984). The final graph refinement and its thresholds here are the swarm's, as in [LARGE_LEAF §1](LARGE_LEAF.md) and [Data.lean](../../../../ErdosSwarm/Erdos530Gap93/Data.lean). The numerical upper bound remains $\sqrt{2/3}$, as in [CONDITIONAL](CONDITIONAL.md).

Write $m=\sqrt M$, $L=\lceil m^{1/8}\rceil$, $U\subseteq[1,M]$, $n=|U|=um>0$. Take $m\to\infty$ first with $K$ fixed, $u=O_K(1)$ and $A>0$ fixed, possibly depending on $K$. The graph $G$ has maximum degree $\Delta<L$. Each unordered pair has a sum label and a positive difference label, treated as different kinds. Write $e_\lambda,h_\lambda$ for the numbers of edges and nonedges carrying a label, and assume $h_\lambda\le H$. Let $N_4$ count additive four-sets (four distinct sites with two equal pair sums), and $Q$ count those spanning no edge. For final leaves we use $H=68L^2$ and $Q=o(m^2)$ **[cited]** (LARGE_LEAF Lemma 3 and §1).

Set $\theta=\theta_A=An/L^2$. A label is heavy at load $e_\lambda\ge\theta$, and an edge is heavy if **either** label is heavy. Everything called light is below the corresponding cutoff. All loads are measured in $G$ **before** deletion, including when we restrict the heavy graph to the remaining sites.

**[paper proof]** With $E=|E(G)|$ each kind of label has total load $E$. Thus
$$
 \sum_{e_\lambda<\theta}e_\lambda^2
 \le 2E\theta\le nL\theta=A u^2m^2/L=o(m^2).
$$
**[cited]** By [LARGE_LEAF Theorem 4(b)](LARGE_LEAF.md), the full square sum is at least $2(N_4-Q)-4HE$, hence at least $(u^2(u^2-4)/8-o(1))m^2$ on leaves with $u$ bounded away from 2 on the upper side. **[paper proof]** There the heavy labels carry a $1-o(1)$ fraction. This ratio concerns squared loads, with no conclusion about the fraction of edges.

## 2. Closing a walk in G

**[paper proof]** Fix an ordered list $\theta_1,\ldots,\theta_j>0$. At step $i$ require an edge with at least one label of load at least $\theta_i$. Let $S_i,D_i$ be the sets of qualifying sums and differences. Each has size at most $E/\theta_i$. From a site $x$, the possible maps are
$$
 x\mapsto s-x\quad(s\in S_i),\qquad x\mapsto x\pm d\quad(d\in D_i).
$$
Every composite is $x\mapsto c-x$ or $x\mapsto x+c$. Distinct endpoints therefore share a prescribed sum $c$ or difference $|c|$ (ignore the identity). Each composite accounts for at most $H$ unordered nonadjacent endpoint pairs. Counting both possible orientations of the walk needs no extra factor, since we take the unordered pair from each realized directed walk. The number of offending pairs is at most
$$
 H\prod_{i=1}^j(|S_i|+2|D_i|)
 \le H\prod_{i=1}^j\frac{3n\Delta}{2\theta_i}
 \le H\prod_{i=1}^j\frac{3nL}{2\theta_i}.
$$
Delete one endpoint from each. Any distinct surviving endpoints of such a walk in the original graph are adjacent, even if intermediate vertices were deleted. For several lists one can sum the costs.

**[cited]** For $j=2$ and equal cutoffs, [Erdos530HeavyPaths.lean](../../../../ErdosSwarm/Erdos530HeavyPaths.lean), theorem `exists_deletion_heavy_paths_close` (P9eo), proves the deletion bound with $\Delta$ and integer threshold. Taking $\lceil\theta\rceil$ changes no qualifying label. **[paper proof]** With $H=68L^2$ the displayed bound gives $153L^8/A^2=(153+o(1))m/A^2$.

### Fewer labels than ordered pairs of maps

**[paper proof]** For two steps with common threshold $\theta$, write $S,D$ for the label sets and $b=|S|, d=|D|$. Let $\mathcal C$ contain the following endpoint labels, ignoring zero differences.

| Steps | Label | Number at most |
|---|---|---:|
| Two sums | difference $\lvert s-s'\rvert$ | $\binom b2$ |
| Two differences | difference $r+r'$ or $\lvert r-r'\rvert$ | $\binom{d+1}2+\binom d2=d^2$ |
| Mixed, either order | sum $s\pm r$ | $2bd$ |

Here $s,s'\in S$ and $r,r'\in D$. The table follows by substitution in the maps, including a possible repeated difference in $r+r'$. Thus $|\mathcal C|\le(7/2)(E/\theta)^2$. The deletion $X_0$ for two steps can be taken to satisfy
$$
 |X_0|\le H|\mathcal C|\le \frac{7H(n\Delta)^2}{8\theta^2}
 \le \frac{119}{2}\frac{L^8}{A^2}.
$$
The last inequality uses the leaf cap. Both asymptotic cost estimates use $L^8/m\to1$.

**[paper proof]** Put $B=\delta\sqrt K$ on the band $n>Bm$. For fixed $A$ independent of $K$ the cost is $o(Bm)$ in the iterated limit. At $A=c/\sqrt B$ the bound divided by $Bm$ tends to $119/(2c^2)$. Thus $c=8$ fits the budget and $c=11$ leaves at least half for large $m$. The rate alone with $c=1$ gives only a constant multiple of the budget by this argument. To get a vanishing fraction one can take $A=B^{-1/3}$. These distinctions matter if further deletions must fit the same budget.

## 3. Which paths still matter?

**[paper proof]** In $G-X_0$ let $J$ be the heavy subgraph. If each two-step walk of $J$ with distinct endpoints closes by a heavy edge, any shortest path of length at least two can be shortened. Thus $J$ is a union of cliques. If a component fails to span a clique of $G$, a shortest heavy path between nonadjacent vertices has length at least three, and its first two steps close by a **light edge**. The converse fails, as §4 shows.

Let $P$ be the set of distinct light closing edges, $W$ the vertices appearing anywhere on these heavy two-step paths, and $\nu$ the largest number of vertex-disjoint such paths. Then
$$
 |W|\le (2+\Delta)|P|,\qquad
 |P|\le \sum_{\lambda\in\mathcal C,\ e_\lambda<\theta} e_\lambda
 \le \theta |\mathcal C|.
$$
Indeed each closing edge has at most $\Delta$ common neighbours, and at least one of its two light labels belongs to the table. Either deleting one endpoint per closing edge or deleting all vertices of a maximal disjoint family suffices. The latter costs at most $3\nu$ because any surviving such path could have been added to the family. At least $\nu$ deletions are needed for the heavy subgraph itself to be a union of cliques.

**[open]** For a further budget $b_0 m$, a bound $3\nu\le b_0m$ would suffice, as would a bound $b_0 m$ on the displayed restricted load sum. **[paper proof]** The table alone gives only $7nL^4/(8A)$ for that sum. Indeed, multiply its bound by $\theta$ and substitute $E\le nL/2$. The square-sum estimate in §1 allows many labels carrying few edges. A disjoint family of size $t$ already needs at least $t/\theta$ distinct light table labels, since the closing pairs are distinct. For $t$ proportional to $n$ this asks for order $L^2/A$ labels against a table bound of order $L^6/A^2$. **[open]** Neither argument settles this packing question for general final leaves. Even a large packing would obstruct the stronger heavy-subgraph conclusion only. [LARGE_LEAF §7 (P1)](LARGE_LEAF.md) asks for cliques in $G$.

## 4. Almost all vertices can be middles

**Proposition [paper proof].** For every fixed $s,A>0$ and all large $M$ there is a host $C\subseteq[1,M]$ with $n=|C|=(s+o(1))m$. Run the final five-rule refinement on $C$ with empty Sidon target. For every tie order all vertices survive. The resulting graph has the following properties.

* $\Delta<L$, $h_\lambda\le68L^2$ and $Q=o(m^2)$.
* Even after dropping all blocks that are missing any internal edge, $(1-o(1))n$ vertices are middles of two heavy edges with a light closing edge. On these remaining blocks, $G$ is a union of cliques.
* The minimum deletion cost to make the heavy graph itself a union of cliques, starting from all of $G$, is $(1+o(1))n/L$.

Take $s=\sqrt K$ for each fixed large $K$ and any $0<\delta<1$. This gives $\Theta(\sqrt K\,m)$ participating vertices in the band, including for $A$ depending on $K$ as in §2. The empty target is allowed by the definition of final leaves. This example only addresses the final refinement. As shown below, the host itself admits no Sidon target of size proportional to $m$.

### Placement [paper proof]

Use $v=\lfloor sm/L\rfloor$ blocks of size $L$, so $n=vL$, and put
$$
 k=\lceil 2L/A\rceil,\quad Y=\{k,\ldots,k+L-3\},\quad
 z_r=2(k+L)+r,\quad B_r=\{0\}\cup Y\cup\{z_r\}
 \quad(0\le r<k).
$$
The core $Y$ is the same in all blocks. Only the rightmost point moves. We cycle over the types $r=i\bmod k$. Thus each type occurs $\lfloor v/k\rfloor$ or $\lceil v/k\rceil$ times.

Let $D_*=3k+2L-1$ and $R=2D_*+1$. As in [LARGE_LEAF Proposition 6](LARGE_LEAF.md), take a prime $v\le p\le2v$ and use the Sidon integers $a_i=2pi+(i^2\bmod p)$, $0\le i<v$ **[cited]** ([DENSITY, “The blocks and the Sidon target”](DENSITY.md)). Block $i$ is $1+Ra_i+B_{i\bmod k}$. The largest site is at most $8Rv^2+R$, which is $O_{s,A}(M/L)<M$ eventually. All offset sums are below $R$. A sum fixes the unordered pair of block indices, even for doubles. A positive difference between blocks fixes the ordered indices, since offset differences lie in $[-D_*,D_*]$ with distinct residues and the nonzero differences of the $a_i$ are unique. Such a difference exceeds $D_*$.

Consequently any additive four-set lies within one block or uses two points in each of two blocks. In the latter case it consists of two equal-length internal pairs, one from each block. A cross-block pair is in at most $2(L-1)$ four-sets, since the other point in its first block has at most $L-1$ choices and the corresponding distance allows at most two partners in the second.

This placement limits the target size. In each occupied block take the distances from its first selected point to all other selected points. In a Sidon set those distances are distinct across all the blocks, and each is at most $D_*$. Hence a Sidon subset of the host has size at most $v+D_*=o(m)$.

### Why the final refiner works [paper proof]

**[cited]** See [queryT and followT](../../../../ErdosSwarm/Erdos530Gap93/Data.lean), [active and advance](../../../../ErdosSwarm/Erdos530Gap/Queries.lean) and the [five-rule description](REACH.md). The final thresholds in order are $L,2L,8L^2,16L^2,1024L^3$.

**[paper proof]** Every query here answers No. We claim only rule 4 ever fires, adding one internal edge per step.

Initially there are no edges or triples. While all added edges are internal and no triples have been stored, degrees are at most $L-1$ and the first three rules cannot fire. Rule 4 cannot select a cross-block pair by the bound just proved. If rule 4 is ineligible, every pair belongs to fewer than $16L^2$ active four-sets. Every four-set containing a given vertex uses a second point of its block, so that vertex lies in at most $(L-1)(16L^2-1)$ active four-sets. This is below the rule-5 threshold. Thus the procedure stops, and each earlier rule-4 query inserted a fresh internal edge. This also fits the step limit $n+\binom n2$. All sites remain, and the active sets at the end are exactly the edge-free four-sets. In particular $4Q\le n(L-1)(16L^2-1)=o(m^2)$.

Fix a length with an internal nonedge $P_0$. Each internal nonedge of that length in another block gives a distinct active four-set with $P_0$, because there are no cross edges. There are fewer than $16L^2$ such pairs outside its block and at most $L$ inside. Therefore at each length at most
$$
 h_*=16L^2+L
$$
internal pairs are missing. Every sum, and every cross-block difference, has at most $L$ pairs in total by the index uniqueness above. This proves the required label cap. At most $b_*=D_*h_*=O_A(L^3)=o(v)$ blocks are defective (missing an internal edge), using $v\sim sL^7$.

### The light edge and its many witnesses [paper proof]

Here $\theta=Av/L$. For sufficiently large $M$ we have $k\ge7$, $L\ge9$ and
$$
 L<\theta,\qquad \lceil v/k\rceil<\theta,\qquad
 \min\{v,4\lfloor v/k\rfloor\}-h_*\ge\theta .
$$
Indeed $v/k\sim\theta/2$, $\theta\sim AsL^6$ and $h_*=O(L^2)$.

Work in offsets in a complete block of type $r$.

1. The pair $0,z_r$ is light. Its length occurs only between the two extreme points of blocks of this type. All other internal lengths are below $2(k+L)$, using $\min Y=k$ and $r<k$. Its sum has load at most $L$.
2. Every core pair and every $0,y$ for $y\in Y$ is heavy. Its length occurs at least once per block before removing missing pairs, hence has load at least $v-h_*$.
3. If $y$ has at least three core points on each side, $y,z_r$ is heavy. Simultaneously moving $r$ and $y$ by the same integer preserves $z_r-y$. One of the directions allows shifts of $0,1,2,3$ in magnitude within the type range. Thus this length occurs in at least four types and has load at least $4\lfloor v/k\rfloor-h_*$. The same argument works for **every** $y$ if $3\le r<k-3$, choosing the direction with room in $Y$.

There are at least $(v-b_*)(L-8)=(1-o(1))n$ middle vertices even when the defective blocks are dropped. This restriction already closes all heavy paths in $G$. In fact the same load bounds apply to edges present in defective blocks. Hence in the whole graph there are at most $v+36\lceil v/k\rceil$ light edges, counting the extreme pair and at most six boundary core positions for each of six boundary types. At least $v-b_*$ distinct light edges close heavy paths in complete blocks. Thus the factor of order $\Delta$ between $|W|$ and $|P|$ in §3 is necessary.

One path per complete block gives a disjoint family of size at least $v-b_*$. To eliminate every obstruction to the heavy graph being a union of cliques, delete all defective blocks and the rightmost point from each complete block. The cost is at most $Lb_*+v=(1+o(1))v$, since $Lb_*=O_A(L^4)=o(v)$. All remaining internal edges are heavy by item 2. This proves the proposition. For the variant in which one simply puts cliques on the blocks, the same asymptotic argument applies with $h_*=b_*=0$.

## 5. Reproduction [exact computation]

Run in this directory with Python 3 and the standard library. The checker imports the accepted [refiner](reach_fastrefine.py) for part C. It uses integers and exact fractions.

~~~sh
python3 -ISB large_leaf2_check.py > /tmp/large_leaf2_check.log
cmp /tmp/large_leaf2_check.log large_leaf2_check.log
~~~

[Checker](large_leaf2_check.py) · [expected output](large_leaf2_check.log)

* **A.** Seed 53002 gives 500 graphs in five families. We count additive four-sets by equal sums and use the actual maximum nonedge load. We check the finite square-sum inequalities, the walk bound with five threshold lists of lengths one through four (including unequal cutoffs), both two-step constants when the cap applies, and deletion to transitivity. Walks are counted by direct neighbour expansion. The finite tests use $L=1+\Delta$ and vary $A$ to include equality and just-above-integer cutoffs.
* **B.** Three small versions of §4 with complete blocks check the same inequalities, both labels of the extreme pairs, the heavy core and the counts of light closings and middle vertices. A and B test finite graph bounds with a chosen level, independently of the asymptotic relation between $L$ and the host size.
* **C.** The final table at $L=4$ runs on 269 blocks, with $k=4$ and empty target. All six internal lengths in each block are distinct, so the check also compares the remaining nonedges at each length with the exact truncated count. We recheck the finite inequalities on its output at $A=2$ and $A=1/8$. This small replay tests the rule mechanics and finite bounds, with no asymptotic conclusion.
* **D.** For $M=L^{16}$ at three levels we check the span, load margins, defect bound and cost by integer inequalities. We print lower bounds on middles and upper bounds on deletions per million sites. These are parameter checks, without constructing the large graphs.

The general claims in this note are paper proofs. P9eo is the cited Lean result for the two-step count. The new construction and improved constant have no Lean formalization here.
