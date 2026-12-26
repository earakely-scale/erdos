# Terminal edges supported by one recorded pair

**Theorem [proved].** Fix an integer $d\ge1$ and any $s\in\mathbb Z$. Let $U\subset\mathbb Z$ be finite. Take any simple graph $G$ on $U$ whose edges are an arbitrary subset of the unordered pairs of distinct sites satisfying

$$ |x-y|=d \qquad\text{or}\qquad x+y=s. \tag{1} $$

Then $G$ is h-perfect. It has at most one induced odd cycle, counting triangles. If one exists, $c=s/2$ is an integer and its vertices in increasing order are $c-jd,c-(j-1)d,\ldots,c+jd$ for some $j\ge1$. Its edges are the consecutive pairs in this list and the edge joining its endpoints. Every odd length $2j+1$ occurs in a graph satisfying (1).

**Edge origins [cited].** In the Erdős #530 refinement, a recorded pair $a<b$ completes an edge $xy$ to an additive four-set, whether the edge was inserted directly by rule 4 or through a forbidden triple by rule 3. The three ways of balancing the sites give $a+b=x+y$, $a+x=b+y$, or $a+y=b+x$. Each edge with this witness therefore satisfies (1) with $d=b-a$ and $s=a+b$. [Terminal edge-origin lemma (T5)](NOTES.md#1-the-terminal-properties-the-chain-proves)

## Proof

**Residue classes [proved].** Difference edges stay on a path $r+d\mathbb Z$. Sum edges apply the reflection $x\mapsto s-x$, so an edge stays within an orbit of at most two residue classes modulo $d$. For two distinct classes in an orbit, index their vertices by $x_k=r+kd$ and $y_k=s-r-kd$. Difference edges change the index by one and reflection edges join $x_k$ to $y_k$. The colours $k\bmod 2$ on $x_k$ and $(k+1)\bmod 2$ on $y_k$ give a bipartition of every subgraph.

For a class fixed by reflection, $t=(s-2r)/d$ is integral. In path coordinates the reflection sends $k$ to $t-k$. If $t$ is odd, index parity gives a bipartition again. If $t$ is even, $c=r+(t/2)d=s/2$ belongs to this class. There is at most one such class. Re-index it by $i=(x-c)/d$. Its possible edges are $i$ to $i+1$ along the path, and $-i$ to $i$ for $i\ge1$. Call a retained edge of the latter form a rung.

**Lean (P9cv).** `colorable_of_no_rung` in [`Erdos530SinglePair.lean`](../../../../ErdosSwarm/Erdos530SinglePair.lean) proves that $G$ is 2-colourable when no rung is present, over all residue classes at once.

**The innermost rung [proved].** With no rung the graph on this class is a subgraph of a path. Otherwise let $j$ be the least positive index whose rung is retained. Split the vertices at that rung into the two induced graphs on $|i|\le j$ and $|i|\ge j$. They meet in the edge $\{-j,j\}$, and no edge joins their private vertices. The outer graph is bipartite. Colour index $i>0$ by $i\bmod 2$ and index $i<0$ by $(|i|+1)\bmod 2$. Both a path step on either side and a rung change colour.

The inner graph is a subgraph of the cycle consisting of the path $-j,-j+1,\ldots,j$ and its end rung. It is that entire odd cycle exactly when all $2j$ consecutive path edges are retained. Otherwise it is a forest. An induced odd cycle using vertices private to both parts would have to pass both ways between the ends of the common edge. That edge would be a chord. A triangle also cannot use both private parts, since they have no edge between them. This proves the asserted description of every induced odd cycle.

**Lean (P9cv).** The same module proves the split at the least rung: `inner_union_outer`, `inner_inter_outer` and `no_cross` (the pieces cover $\mathbb Z$, meet in the ends of the rung, and have no edge between their private parts), `colorable_outer` (the outer piece is 2-colourable) and `inner_cases` (the inner piece is 2-colourable or a cycle of length $2j+1$). H-perfection itself is proved in Lean too: the pieces and the clique sums in the modules linked in the two paragraphs below, and the theorem in the module linked after them.

**Stable-set polytopes of the pieces [proved].** Write $\mathrm{STAB}(G)$ for the convex hull of incidence vectors of stable sets. A graph is h-perfect when nonnegativity, the clique inequalities $z(Q)\le1$ (including singletons), and the induced odd-cycle inequalities $z(C)\le(|C|-1)/2$ describe this polytope. Here $z(S)=\sum_{v\in S}z_v$.

For a bipartite graph with sides $A,B$, choose $u$ uniformly in $[0,1]$. Take $v\in A$ when $u<z_v$ and $w\in B$ when $u>1-z_w$. The edge inequalities make the result stable, and the inclusion probabilities are the given coordinates. For an odd cycle of length $2j+1$, consider the relaxation given by the bounds $0\le z_v\le1$, the edge inequalities and $z(C)\le j$. A point with a zero coordinate belongs to $\mathrm{STAB}$ by the bipartite path argument after deleting that vertex. A coordinate equal to one forces its neighbours to zero. At an extreme point with all coordinates strictly between zero and one, at least $2j$ edge inequalities must be tight because only one further constraint, the rank inequality, can be tight. All $2j+1$ tight would force all coordinates to $1/2$, violating the rank bound. With exactly $2j$ tight, the coordinates along the tight path alternate $u,1-u,\ldots,u$, with sum $j+u>j$. This proves h-perfection of the odd cycle, including the triangle.

Lean: [Erdos530HPerfectPieces.lean](../../../../ErdosSwarm/Erdos530HPerfectPieces.lean) proves that finite bipartite graphs and all cycles are h-perfect (P9cu), by a circular-arc averaging argument for the odd cycles; the clique sums and the theorem of this note are not in that module.

**Clique sums [proved].** H-perfection is preserved when two induced graphs meet in a clique and no edge joins their private vertices. A point satisfying the clique and odd-cycle inequalities restricts to a point of each stable-set polytope. In distributions of stable sets realizing those two restrictions, the intersection with the common clique has the same law on both sides. It chooses each vertex with its specified marginal and is otherwise empty. Condition on this common choice and glue the two stable sets. Their union has the required marginals. The empty clique gives disjoint unions. Applying this to the innermost rung and then to all residue orbits proves the theorem. [Stable-set gluing, Lemma 1b](../cmax/NOTES.md#1-three-reductions-proved)
[Lean proof of clique gluing and the converse](../../../../ErdosSwarm/Erdos530CliqueSum.lean)

**Lean (P9cz).** [`Erdos530SinglePairHPerfect.lean`](../../../../ErdosSwarm/Erdos530SinglePairHPerfect.lean) assembles these steps. `hPerfect_induce` and `hPerfect_of_pair` prove that every finite graph satisfying (1) is h-perfect, and `hPerfect_of_component_pairs` proves the componentwise bound below, where each component has its own pair. The edge origins (T5), the description and uniqueness of the induced odd cycle, and the all-rules consequence are not Lean-checked there.

**Sharpness [proved].** Given $j\ge1$, set $c=2j+1$ and choose $a=c-1$, $b=c+1$. Use vertices $1,3,\ldots,4j+1$. Keep every consecutive difference-two edge and the reflection edge $\{1,4j+1\}$. These edges produce an induced $C_{2j+1}$. In particular, $(a,b)=(4,6)$ gives the pentagon $1,3,5,7,9,1$. Its clique number is two. Two colours would have to alternate around an odd cycle, and three suffice, so its chromatic number is three. This h-perfect graph is imperfect. The example concerns the arithmetic support (1). Reachability of a given edge subset is a separate condition of the refinement.

## Consequence for Erdős #530

**Componentwise bound [proved].** Suppose each connected component containing an edge in a terminal graph $G$ has one recorded pair for which all its edges satisfy (1). The pair may vary by component. Then $G$ is h-perfect by the theorem and disjoint-union gluing. The same argument works if each piece of a clique-cutset decomposition has its own witnessing pair. [Componentwise reduction, Lemma A](NOTES.md)

**All-rules consequence [cited].** Every independent-set rule on such a graph satisfies the clique value for a product retention law. Explicitly, if $\pi_v$ is the retention probability and $\gamma_v$ is the selection probability with $v$ forced present, then for all $w_v\ge0$,

$$ \sum_{v\in V(G)} w_v\,\pi_v(2-\pi_v)\,\gamma_v^2 \;\le\; \alpha_w(G), $$

where $\alpha_w(G)$ is the maximum weight of a stable set. This follows by applying the all-rules result for h-perfect graphs. [All-rules bound for h-perfect graphs](../oddcycle/OMEGA4.md) · [Restriction and gluing](../cmax/NOTES.md)

**Obstruction and deletion [proved].** A non-h-perfect component needs a heavy edge or record edges from at least two distinct recorded pairs in (T5). A single compatible pair certifies h-perfection even if the refinement originally tagged some of its edges differently.

This gives an explicit sufficient deletion set. Take a vertex cover of the heavy edges, then give each remaining edge one recorded-pair witness from (T5). Also delete every vertex incident to two distinct assigned witnesses. Along any surviving path, consecutive edges now have the same witness, so each component has a single witness. Write $B$ for the deleted vertices. Conditioning a selection rule on the retained sites in $B$ and using convexity of the squared marginals gives the displayed bound on $G$ with additive error at most $\sum_{v\in B}w_v\pi_v(2-\pi_v)$, since $\gamma_v\le1$. At fixed retention and target density the endpoint weights are $O(m)$, with $m=\sqrt M$. A uniform $|B|=o(m)$ would therefore cost $o(M)$ in the container bound. The density of mixed components on the reachable terminal graphs and a sufficient uniform deletion estimate remain open. [Deletion estimate after Proposition 6](../reduce/NOTES.md)

## Finite checks

**Coverage [proved].** It suffices to check $U=[-4,4]\cap\mathbb Z$, $1\le d\le9$ and $-8\le s\le8$ to cover all edge subsets on any set of sites in nine consecutive integers, for every choice of $d$ and $s$. Translation changes $s$ by twice the shift and preserves $d$. A step greater than eight produces the same difference edges as step nine. Distinct sites in this interval have sums from $-7$ through $7$, so $s=8$ represents every sum outside that range. A graph on fewer sites extends to the whole interval by adding isolated vertices. Removing those isolated vertices preserves h-perfection and every induced cycle.

**Verification [exact computation].** For each parameter choice the checker enumerates every subset of the eligible edges. Whenever the parameters come from an integer record pair disjoint from the sites, it also sorts each four-set and checks independently that its outer and inner pairs have the same sum exactly when the edge is eligible. For each subgraph it compares the predicted odd-cycle vertex set with the triangles and induced holes found by direct enumeration. The accepted census certifies h-perfection by decomposing at clique cutsets. Each support graph has maximum degree at most three, whereas an odd antihole on at least seven vertices has minimum degree at least four. The hole search runs to the full order of the graph. All graph verdicts use integers or exact fractions. [Checker](single_pair.py) · [Run log](single_pair.log) · [Census implementation](../../terminal-census/census.py)

| Exhaustive family | Edge subsets checked across the family | No induced odd cycle | Triangle | $C_5$ | $C_7$ | $C_9$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Interval $[-4,4]$, 153 independent choices of $(d,s)$ | 40,646 | 38,437 | 2,016 | 176 | 16 | 1 |
| All 55 record pairs in $[1,11]$, on the other nine sites | 19,152 | 18,544 | 576 | 32 | 0 | 0 |
| $(a,b)=(8,10)$ on $1,3,\ldots,17$ | 4,096 | 3,511 | 512 | 64 | 8 | 1 |

**Count by length [proved].** If $e$ edges are eligible, an induced cycle of length $2j+1$ requires that the host include every site $c+id$ for $-j\le i\le j$. On such a host it prescribes $2j$ present path edges, the $j$th rung present and $j-1$ smaller rungs absent. Exactly $2^{e-3j}$ edge subsets meet those conditions. In the last row $e=12$ and $1\le j\le4$. Across the three families the count is 63,894 parameter and edge-set cases, allowing repetitions across parameters. The checker also constructs the sharp examples up to $C_{15}$, checks both clique and chromatic numbers of the pentagon, and rejects the wheel on a five-cycle. [Run log](single_pair.log)

On the published $M=500$ second-stage seven-cycle the checker reruns the refinement and recovers five edges from $(21,25)$ and two from $(316,326)$. Four vertices see both witnesses. The seven sites are $485,487,\ldots,497$, so a single witness for the whole cycle would force step $d=2$ by the theorem. Its actual edges have differences 4 and 10. [Reachable cycle and saved inputs](../../terminal-census/NOTES.md)

The checker uses Python 3.10 or later, its standard library, and the accepted census modules in this repository. From this directory, reproduce the log with

```sh
python3 -IB single_pair.py > /tmp/erdos530-single-pair.log
diff -u single_pair.log /tmp/erdos530-single-pair.log
```

The broader #530 literature in the offline collection includes Phal and Gemini's strict upper bound and Bailleul and Riblet's lower coefficient $1/(3\sqrt3)$. The October 2026 sidon-palomar report is the earliest proof of the lower coefficient $2/(3\sqrt3)$ in that collection, followed by Park's proof. [Phal–Gemini](https://github.com/google-deepmind/formal-conjectures/pull/8984) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)
