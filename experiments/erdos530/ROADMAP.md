# Erdős #530 roadmap

Let $\ell(N)$ be the minimum, over $N$-point sets of reals, of the size of their largest Sidon subset.
A Sidon subset has distinct unordered pair sums, including doubles. Write $r_N=\ell(N)/\sqrt N$.
Phal and Gemini ruled out $r_N\to1$. The sharp asymptotic bounds remain open. [Problem and history](NOTE.md) · [Phal–Gemini paper](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)

## Proved bounds

| Range | Lean-checked upper bound | Accepted proof |
|---|---|---|
| $N\to\infty$ | $\limsup r_N\le\sqrt{2/3}$ | [Variable retention](../../ErdosSwarm/Erdos530Marginal/MainTwoThirds.lean) |
| $N\ge2^{1024}$ | $r_N<0.817$, improving $0.82$ at the same cutoff | [0.817](../../ErdosSwarm/Erdos530Marginal/Main817.lean) · [0.82](../../ErdosSwarm/Erdos530Marginal/Main82.lean) |
| $N\ge2^{480}$ | $r_N<0.929495$ | [Four-fifths split](../../ErdosSwarm/Erdos530Gap9295/Final9295.lean) |
| $N\ge2^{332}$ | $r_N<0.93$ | [93/100 row](../../ErdosSwarm/Erdos530Gap93/Final93.lean) |

The paper proof with exact arithmetic checks gives $r_N<0.81650$ for $N\ge2^{1018}$. [Finite upper rows](upper-push/NOTES.md)

**Lower bound.** The 3 October sidon-palomar report gives the earliest proof in the supplied papers of $c_0=2/(3\sqrt3)\le\liminf r_N$, doubling Bailleul–Riblet's coefficient.
Park proved it independently in November. Both have Lean proofs. The literature notes also record a July write-up by PatoLocos. [Attribution](NOTE.md) · [Bailleul–Riblet](https://arxiv.org/abs/2605.03181) · [October report](https://github.com/xinjiegit/sidon-palomar/blob/7a3e0ae77/docs/research-report.tex) · [Park](https://doi.org/10.5281/zenodo.24528338)

The repository's Lean fixture proves $c_0\le\limsup r_N$ and $6\sqrt7/49\le\liminf r_N$. [Local lower bounds](headline/CheckHeadline.lean)

## Open directions

**Upper bound via maximum independent sets** (`t-656776cb65`). Retain each vertex $v$ of a finite graph $G$ independently with probability $\pi_v\in(0,1)$.
For any rule selecting a maximum-cardinality independent subset of the retained vertices, let $p_v$ be the chance it selects $v$.
Does $(C_{\max})$ hold for all $w_v\ge0$, with $\alpha_w(G)$ the maximum independent-set weight?

$$
\sum_v w_v\,\frac{2-\pi_v}{\pi_v}\,p_v^2\ \le\ \alpha_w(G).
$$

At common retention $q$, replacing $q(2+q^3)/3$ by $q/(2-q)$ would give $\limsup r_N\le1/\sqrt2$.
A replacement factor $d(q)$ with $d(q)/q\to\kappa<2/3$ as $q\downarrow0$ would give $\limsup r_N\le\sqrt\kappa$.
For #530 it suffices to handle one maximum rule on each terminal graph, with unit and endpoint weights.
Fixed-priority greedy rules satisfy the inequality. All rules satisfy it on perfect graphs, $C_5$, $C_7$, $C_9$, $C_{11}$, the 5-wheel $W_5$, the 7-wheel $W_7$, the 7-antihole $\bar C_7$, and their closure under clique-sums and induced subgraphs, and on every h-perfect graph with at most twelve vertices. $\bar C_7$, $C_9$, $W_7$ and $C_{11}$ were done by exact computation over all 123 060, all 34 242, all 522 200 and all 555 720 generic maximum-weight rules (t-35a3498a34, t-999d5a5e8d, t-35e82982e6, t-f349ff0cff). The 9-antihole $\bar C_9$ has no rule enumeration (out of reach); its rank facet is covered by S7 in the next paragraph.
For the $\alpha=2$ rank facet $x(V)\le2$ (t-20fcb0df8f), a clique-swap lemma proves the bipartite-complement case split by split [proved], and every odd antihole $\bar C_{2k+1}$ reduces to one split-average statement on the full-support patterns of $C_{2k+1}$ (Conjecture S7) [proved reduction]. The facet holds on all 107 and 778 non-bipartite triangle-free complements with 8 and 9 vertices at 1000 random weight/retention pairs each [computation], while split averaging fails at odd girth 5 [computation]. For the complements of the 104 eight-vertex graphs $H$ of odd girth five, one fixed 128-box midpoint subdivision in the canonical vertex labellings certifies the rank bound on the entire retention cube for 100 sampled generic maximum-$a$ rules and 100 sampled abstract edge-first rules per graph [computation]. For $H=C_5\sqcup 3K_1$, all 1,123,200 labelled abstract rules satisfy it, including all 36,720 generic maximum-$a$ rules [exact computation]. **S7 holds on every odd cycle $C_{2k+1}$ with $k\ge3$, for every priority rule** (t-920f518374): on $C_{13}$ and longer by a paper proof (cx-north-wren's argument: Lemma C on the two colour classes of $C_n-x$ for a vertex $x$ missed by the first edges, with a $1/64$ deficit from unmatched zero splits paying for $P(x\in K)\le2^{-k}$) [proved], and on $C_7$, $C_9$, $C_{11}$ by exhaustive computation over every edge priority list, with a vertex-list-free bound for splits where one copy is edgeless [computation]. Hence the rank facet $x(V)\le2$ holds on every odd antihole $\bar C_{2k+1}$, $k\ge3$, for every generic maximum-a rule [proved for $k\ge6$; computation for $k=3,4,5$; with the proved reduction]. It fails for split averaging on $C_5$ (17/8). The general $\alpha=2$ facet (other triangle-free complements) stays open. [α = 2 facet](upper-marginal-sharp/alpha2/NOTES.md) · [S7 on cycles](upper-marginal-sharp/alpha2/S7.md) · [Odd-girth-five certificates](upper-marginal-sharp/alpha2/girth5.md)
For every graph with at most seven vertices, every independent-set rule satisfies the inequality at every retention vector **[exact computation]**. The census covers all 996 connected isomorphism classes and certifies the 21 additional weighted facet supports on their full retention boxes. [Seven-vertex theorem and replay](upper-marginal-sharp/exact7/NOTES.md)
A seeded search for violations of the S7 split-average bound on $C_{13}$ and $C_{15}$ reached exactly 2 on each cycle **[computation]**. [Priority rules, witnesses and search logs](upper-marginal-sharp/alpha2/S7search.md)

On $C_4$ every maximum rule breaks the greedy coupling. $C_{13}$ and longer odd holes are open; on them the case $(\Omega)$ below is proved when no four consecutive vertices are in exactly one copy [proved, partial; t-c87780d955]. On line graphs $L(H)$, $(C_{\max})$ reduces to the odd-set facets $x(E(S))\le(|S|-1)/2$ of $H$'s matching polytope [proved]. For every 2-connected factor-critical $H$ on 5 vertices other than $K_5$ and 13 on 7 vertices (including $C_7$ plus one or two chords), 5 554 distinct sampled generic maximum-matching rules pass every odd-set facet on the whole box [computation: exact Bernstein certificates for sampled rules, not all rules] (t-9a1d836712). With the seven-vertex theorem, every odd-set facet whose $H[S]$ has at most 7 edges holds for every rule on every line graph [proved from that exact computation]. The general odd-set inequality is open. [Open inequality and payoff, §§2, 7, 9](upper-marginal-sharp/NOTES.md) · [Greedy proof](upper-marginal-sharp/greedy/NOTES.md) · [Exact cycle certificates](upper-marginal-sharp/cmax/NOTES.md) · [5-wheel, 7-antihole, 9- and 11-cycle certificates](upper-marginal-sharp/antihole/NOTES.md) · [Line graphs](upper-marginal-sharp/linegraph/NOTES.md) · [Terminal weights](upper-push/NOTES.md)
For every non-bipartite $H$ of odd girth at least seven on at most ten vertices (1, 3, 22 and 136 graphs on 7–10 vertices), every ordering of its edges followed by its vertices satisfies the rank bound $x(V)\le 2$ on $\bar H$ after averaging over the splits of each retention pattern [exact computation]. [S7 graph certificates](upper-marginal-sharp/alpha2/S7graphs.md), [ten vertices](upper-marginal-sharp/alpha2/S7graphs10.md). The 1094 graphs on eleven vertices are not finished: about 13 CPU-h measured and extrapolated, 148 done, all at 2 [partial computation].
On every odd cycle of length at least seven, the larger colour class after deleting the last priority edge has split average at most one, which gives S7 on these cycles and $(C_{\max})$ on their complements for every randomized maximum-cardinality rule **[proved on paper]**. [Alternating-set proof](upper-marginal-sharp/alpha2/D.md)
S7 holds for every edge-first priority rule on every graph of odd girth at least nine, giving the rank inequality $x(V)\le 2$ on its complement for every randomized maximum-cardinality rule **[proved on paper]**. Counting unmatched zeros on separating splits halves the previous allowance for outside pivots. [Proof through odd girth nine and exact checks](upper-marginal-sharp/alpha2/S7girth11.md) · [Earlier proof for odd girth at least thirteen](upper-marginal-sharp/alpha2/S7beyond.md)

Complete joins (`t-9746dea30f`, partial). [Proved] The join's STAB, facets and $\Psi$ are explicit: $\Psi_{G_1\vee G_2}=\sqrt{\Psi_1^2+\Psi_2^2}$, and the facets are normalized sums of side facets. Facets with a clique on one side reduce to iterated cones $G\vee K_m$, and the cone inequality has no slack on $K_2$.
[Exact computation] All rules satisfy the inequality on $C_5\vee K_2$: all 34 360 generic maximum-weight rules pass the Bernstein check of $x(C_5)+2x(K_2)\le2$. [Proved from this and $W_5$] The same holds on $C_5\vee B$ for every bipartite $B$. [Exact computation] All rules satisfy it on $W_7=C_7\vee K_1$: all 522 200 generic maximum-weight rules pass the Bernstein check of $x(C_7)+3x_h\le3$ (t-35e82982e6). [Proved from this and Corollary K1] So do all rules on $C_7\vee\bar K_m$ for every $m$.
Whether the clique value passes from $G_1,G_2$ to $G_1\vee G_2$ in general is open, even for cones. [Computation] Exact samples on $\bar C_7\vee K_1$ and $C_5\vee C_5$ (and on $W_7$, now exact) (1000 generic $a$ × 7 rational $\pi$ each, maximum and every-rule versions) find no violation. [Join reduction and checks](upper-marginal-sharp/join/NOTES.md)

Odd cycles in general [proved reduction, partial; t-581992d587]: on $C_{2k+1}$ every Bernstein coefficient of the rank facet is $k$ minus a split-averaged two-copy count $\mu$, and $\mu\le k$ is false on $C_5$ but true on $C_7$. For $k\ge4$, $\mu\le k-1$ on $C_{2k-1}$ implies $\mu\le k$ on $C_{2k+1}$ except in one case $(\Omega)$ of patterns: no pattern zero, no dominant vertex, every local maximum of the weights in exactly one copy, and two adjacent vertices in exactly one copy. So the rank facet on every odd cycle reduces to $(\Omega)$ for $k\ge4$. In $(\Omega)$, $\mu\le k$ holds for every $k\ge2$ when the one-copy vertices contain no four consecutive vertices, by a flip lemma and a parity edge count [proved; t-c87780d955]; $(\Omega)$ with four consecutive one-copy vertices is open. Exact checks of every pattern and every split of $10\,000$ random rules on $C_9$ and on $C_{11}$, and of all 148 $C_7$ rule classes, find no violation [computation]. [Odd-cycle reduction](upper-marginal-sharp/oddcycle/NOTES.md) · [Case $(\Omega)$ without four consecutive ones](upper-marginal-sharp/oddcycle/OMEGA.md)
Odd wheels [proved reduction; t-2c4df03a87]: for $k\ge2$, $\mu\le k$ on the full-support patterns of $C_{2k+1}$ implies the wheel facet $x(\text{rim})+k\,x_h\le k$, and so $(C_{\max})$, on $W_{2k+1}=C_{2k+1}\vee K_1$ for every maximum rule at every $\pi$; its one finite lemma is checked exhaustively [computation]. With the exact $C_7$ and $C_9$ results this gives $(C_{\max})$ on $W_7$ and on the 10-vertex $W_9$, which is not h-perfect. The route does not reach $W_5$, where $\mu\le2$ fails on $C_5$ ($W_5$ is in the all-rules list above), and the every-rule version on $W_9$ stays open. [Odd wheels](upper-marginal-sharp/join/wheels.md)

On $K_{3,3}$ at $0<q\le1/6$, every maximum rule has a larger sum of squared marginals than any fixed greedy order, even after averaging the squared greedy marginals over orders.
Attaching private cliques shows that proving the weighted inequality for every maximum rule on every well-covered graph would prove it for every independent-set rule on every graph.
Near common retention $q=1$, every maximum rule satisfies the inequality on every STAB facet, for all $q$ in some interval $(1-\varepsilon_0(G),1)$, on every graph that attack C searched with at most eight vertices and on every imperfect graph with $\alpha=2$ and at most ten vertices (5 + 113 + 3 207 = 3 325 searched graphs and 107 + 778 + 6 693 α = 2 graphs; no undecided cell) [exact computation, ε-expansion to order 4]. For heterogeneous $\pi_v=1-d_v\varepsilon^{r_v}$ ($d_v\ge 1$, $r_v\in\{1,2\}$), every maximum rule satisfies every nonclique STAB facet for all $\varepsilon$ in some $(0,\varepsilon_0(G,d,r))$ on 50 sampled directions per graph on the 3 207 searched $n=8$ graphs and the 107 α = 2 graphs with $n=8$, and on every $d\in\{1,2\}^V$ or $r\in\{1,2\}^V$ on $C_5$, $C_7$, $W_5$, $\overline{C_7}$ (weighted layer identity [proved]; no violation, no undecided cell to order 8) [exact computation, sampled directions]. All directions and a uniform $\varepsilon_0$ are open. [Near q = 1](upper-marginal-sharp/search/NOTES.md#near-q--1-t-7bc29bae07-exact-computation), [Heterogeneous near π = 1](upper-marginal-sharp/search/NOTES.md#heterogeneous-near-π--1-t-26364b13f4)
For #530, a loss of $o(\sqrt{qM})$ in expected size for the best fixed order, uniformly on the relevant terminal graphs, suffices for the $1/\sqrt2$ coefficient when $M\to\infty$ before $q\downarrow0$.
On each full-fibre Singer family the loss is $o(\sqrt M)$ at fixed $q$. [Reduction, exact obstruction and terminal examples](upper-marginal-sharp/reduce/NOTES.md)

Route 1 of the open core asks for a uniform $s^*>3/4$ for the random-side repair of conflicts between two retention copies. On complete bipartite graphs at common retention $q$, with ties to a fixed side, it holds: $s^*\ge7/9$ at every $q$ [cited: cx-north-wren's paper proof, swarm entry 40974].
On the tabulated grids ($q=1/2,\dots,1/100$, $a,b\le8/q$) $s^*\ge0.8341$ [numerical, minima rechecked exactly], and the worst case is a star with ties to the centre at $bq\approx1.37$ (not at every $q$: $K_{2,2}$ is lower at $q=3/4$). The star's $q\downarrow0$ value, $0.83245\ldots$, has a proved closed form; it bounds the infimum from above, and that it equals the infimum is conjectural [numerical]. Route 1 is still open on general graphs. [Exact bipartite $s^*$](upper-marginal-sharp/maxrule/conf_bipartite.md)

**Lower bound via triples in small cells.** For an $N$-point integer set $A$, let $R$ count its points $a$ with $a\theta+t\bmod1$ in a fixed arc of length $1/(2m)$. Take independent uniform circle variables $\theta,t$ and a Singer modulus $m\sim3N/4$.
Fix $\eta>0$. Are there an integer $K\ge3$ and $\delta>0$ such that $\mathbb E[\binom R3\mathbf1_{R\le K}]\ge\delta$ on every sufficiently large input with additive energy $E(A)\le\eta N^3$?
This would give coefficient at least $c_0+3\sqrt3\,\delta/(2K)$ on those inputs, and the positive-energy theorem would give a uniform gain. [Truncated surplus, Lemma 1](lower-fourth/NOTES.md#2-what-survives-a-per-triple-condition) · [Energy regimes](lower-low-energy/NOTES.md)

The per-triple conditional-mean criterion fails (`t-dbe134cd0a`). On sparse subsets of short intervals of energy $\Theta(N^{11/4})$, triples with bounded conditional excess carry $o(1)$ hit mass. Some of these same examples have $\Pr(R=3)\to e^{-2/3}(2/3)^3/6$. On separated rows the criterion gives $59\sqrt3/243$ at the classical load and $0.44386616\ldots$ at the optimal load. [Counterexample, constants and exact checks](lower-triple/NOTES.md)

An alternative on middle-energy inputs (`t-6d127193c0`) is to find $B\subseteq A$ with $(1/2+\epsilon)N$ or more distinct point classes modulo its pair-sum relations over $\mathbb F_p$, for $p\sim\sqrt{3N/4}$.
Fixed $0<\epsilon\le1/4$ gives coefficient $c_0(1+\epsilon-2\epsilon^2)$. [Restriction tests and payoff](lower-synthesis/NOTES.md)

**Transfer to $B_3$ subsets** (`t-f56de1254f`). Define $\ell_3(N)$ using distinct unordered triple sums, repetitions allowed.
The proved lower coefficient is $0.358512\ldots$. The interval maximum in #241 gives the upper benchmark $u=(2/0.574636066)^{1/3}\approx1.5155$.
To prove $\limsup_{N\to\infty}(\ell_3(N)/N^{1/3})<u$, seek a container lemma reducing triple-sum conflicts to pairwise constraints after recording a seed and controlling the resulting weighted pair counts.
A collision can retain several unrecorded points. The naive third-moment transfer tends to zero as retention falls, contradicting the template floor $\sup_{x>0}(1-e^{-x})/x^{1/3}\approx0.686628$ for Bernoulli-thinned intervals. [Transfer argument and obstruction, §§0–1](method-transfer/NOTES.md) · [Lower coefficient](bh/NOTES.md)

**Limit of the earlier upper-bound method.** Isolated vertices and disjoint edges attain the deletion estimate based on vertex count and independence number alone.
At radius $5/4$ the per-centre kernel gain is at most $7643/25000$. The proposed slope $4$ starting at outsider mass $0.3$ would need about $0.4145$ there.
A joint estimate using the same seed at every centre could escape this obstruction. [Matching example, Proposition A1](upper-new-lever/NOTES.md) · [Exact kernel obstruction](upper-local-slope/NOTES.md)

## Superseded tasks to skip

| Old task IDs | Accepted result |
|---|---|
| `t-ddc126b735` | [102/103 theorem](../../ErdosSwarm/Erdos530Gap103/Main.lean) |
| `t-1c9a9fc1c5`, `t-ca5e307f22` | [74/75 theorem](../../ErdosSwarm/Erdos530Gap75/Main512.lean) |
| `t-28899c6ca3`, `t-2b8af51150`, `t-32318ad329` | [4,833 box certificates](../../ErdosSwarm/Erdos530Gap96/BoxReplay.lean) · [24/25 theorem](../../ErdosSwarm/Erdos530Gap96/Main96.lean) |
| `t-0297659af8`, `t-776e845400` | [93/100 terminal estimate](../../ErdosSwarm/Erdos530Gap93/FinalReps.lean) · [All fixed progressions](../../ErdosSwarm/Erdos530Gap93/ProgressionPrefixes.lean) |
| `t-6e4b61e654` | [Reflected Sidon sets refute the Sidon inverse hypothesis at $3/4$ and $89/100$](upper-sih-containers/NOTES.md) |

Update this page in the same change that lands a new #530 result.
