# Which small obstructions can two recorded pairs or three edge lengths realize?

Part of PRIORITY t-b90d515265 (task t-ea5e56ac9c). Two theorems are already accepted here. An edge set supported by one recorded pair is h-perfect ([SINGLE_PAIR.md](SINGLE_PAIR.md)). So is any integer graph with at most two edge lengths ([TWO_LENGTHS.md](TWO_LENGTHS.md)). This note asks which small non-h-perfect graphs the next cases can make: two recorded pairs, or three lengths. [Checker](realize.py) · [Log](realize.log)

Everything below is **[exact computation]**: stdlib Python with integer and `Fraction` arithmetic and assertions on. Paper arguments used by the checker are labelled **[paper proof]**.

## Definitions

H-perfection is defined as in TWO_LENGTHS.md. A graph is h-perfect when its stable-set polytope equals $H(G)$, the set of $x\ge0$ with $x(Q)\le1$ for every clique and $x(C)\le(|C|-1)/2$ for every induced odd cycle of length at least five. Induced odd holes together with edges imply every odd-circuit inequality (TWO_LENGTHS.md, step 4), so this matches the usual clique and odd-circuit definition. A graph is **minimal** non-h-perfect when it is not h-perfect but every vertex-deleted subgraph is. H-perfection is inherited by induced subgraphs, so every non-h-perfect graph contains a minimal one as an induced subgraph.

A graph $H$ is **realized as an edge subset** if there are distinct integer sites $p_v$ with $E(H)$ inside the allowed pairs. Non-edges of $H$ are unconstrained. Two families of allowed pairs are tested:

- **(a)** three lengths: $|p_u-p_v|\in\{d_1,d_2,d_3\}$, with the $d_i$ distinct and positive;
- **(b)** two pairs: $p_u+p_v\in\{s_1,s_2\}$ or $|p_u-p_v|\in\{d_1,d_2\}$, with $s_1\ne s_2$, and $d_1\ne d_2$ distinct and positive.

The checker also runs (b) with one sum ($s_1,d_1,d_2$), (b) with one difference ($s_1,s_2,d_1$), one pair ($s_1,d_1$) and two lengths ($d_1,d_2$). A parameter that no edge uses is free.

## 1. Minimal non-h-perfect graphs on at most 8 vertices

**Method.** `search/graphs.all_graphs(n)` lists every graph up to isomorphism. Its counts 1, 2, 4, 11, 34, 156, 1 044 and 12 346 are asserted against OEIS A000088. The checker goes up in $n$. A graph is marked not h-perfect without clipping when some vertex-deleted subgraph already fails, since failure is inherited. Otherwise the unit cube is clipped by the rows of $H(G)$: maximal cliques plus induced odd holes, from `terminal-census/census.py`. The loop is the one in `exact7/verify_facets.verify_graph`, returning the vertex list instead of asserting. The graph is h-perfect exactly when every vertex is a stable-set indicator.

**Consistency checks (asserted).** Every clipped perfect graph (one with no odd hole or odd antihole) came out h-perfect. Every clipped graph that fails contains an odd hole or an odd antihole.

| n | graphs | clipped | not h-perfect | minimal |
|---|---:|---:|---:|---:|
| ≤ 5 | 52 | 52 | 0 | 0 |
| 6 | 156 | 156 | 3 | 3 |
| 7 | 1 044 | 970 | 76 | 2 |
| 8 | 12 346 | 9 860 | 2 507 | 21 |

There are **26 minimal non-h-perfect graphs on ≤ 8 vertices**, M1–M26 in the log, each with its graph6 code and edge list. Some of them have names:

- M3 = $W_5$;
- M5 = $\bar C_7$;
- M26 = $W_7$;
- M2 = $C_5$ with one vertex replaced by an edge (graph6 ``E`]o``);
- M4 = `F@U^?`, one of the three non-Hamiltonian 9-edge hosts of t-1dd9c0a74c.

**Certificates.** For a minimal graph, every fractional vertex of $H(G)$ has full support (asserted). **[paper proof]** If $x_v=0$ at a vertex $x$, that vertex lies in the face $x_v=0$. This face is $H(G-v)\times\{0\}$, because the cliques and holes of $G-v$ are those of $G$. A hole through $v$ restricts to a path whose bound follows from edges. That face is integral when $G-v$ is h-perfect.

At a full-support fractional vertex $x$, let $w$ be the sum of the clique and hole rows that are tight at $x$. Then $w\cdot x=\sum b$, while a stable set reaches $\sum b$ only if it is tight on all those rows. Those rows determine $x$, so a stable set cannot reach it. Thus $w\cdot x>\alpha_w$. For each graph, `census.check_point` re-verifies the pair $(x,w)$ against every row and against $\alpha_w$ computed by brute force. Examples: $W_5$ has $x=(2/5,\dots,2/5,1/5)$ and $w=(3,3,3,3,3,5)$, giving $7>6$. $W_7$ has $x=(3/7,\dots,3/7,1/7)$ and $w=(3,\dots,3,7)$, giving $10>9$.

## 2. Realizability

**Method.** Each edge gets a label: a sum $s_j$, or a signed difference $p_v-p_u=\pm d_j$. Edges are taken in BFS order from vertex 0. Each new vertex arrives by a tree edge and is followed by its back edges. Along the tree, every site becomes an integer linear form in $(p_0,s_1,s_2,d_1,d_2,d_3)$. Each back edge adds one linear relation. **[paper proof]** Realizability over $\mathbb Q$ holds exactly when the forms $p_u-p_v$, $s_j$, $s_i-s_j$, $d_j$ and $d_i\mp d_j$ all stay off the span of the relations. A rational vector space is not a finite union of proper subspaces, so one generic point avoids all of them at once. It can then be scaled to integers and translated so that all sites are at least 1. Each sum moves by twice the shift.

**[paper proof]** A recorded pair $a<b$ gives $s=a+b$ and $d=b-a$. Over $\mathbb Z$ this needs $s\equiv d\pmod 2$. Doubling every site and parameter of a witness arranges that, and any sum may be matched with any difference. So the rational question is the right one. For example, the $W_5$ witness below, doubled, uses the pairs $(7,11)$ and $(6,8)$.

The search is exhaustive with two reductions. Parameters are renamed by order of first use, and each $d_j$ gets $+$ at its first use. Any partial labelling that forces a form into the span is pruned; the span only grows, so the pruning is safe. A realizable graph gets an integer witness, and `verify` recomputes every edge from the sites. An unrealizable graph gets its search-node and pruned counts in the log.

| graph | (a) 3 lengths | (b) 2 pairs | (b), one sum | (b), one difference |
|---|---|---|---|---|
| M3 = $W_5$ | yes | yes | **no** | no |
| M14 = `G@UeB{` | yes | yes | **no** | no |
| M5 = $\bar C_7$ | **no** | **no** | no | no |
| M26 = $W_7$ | **no** | **no** | no | no |
| the other 22 | yes | yes | yes | no |

Neither one pair nor two lengths realizes any of the 26.

**Findings [exact computation, minimal graphs on ≤ 8 vertices].**

1. Three lengths realize 24 of the 26 minimal obstructions, and so do two recorded pairs; it is the same 24. The exceptions are $\bar C_7$ and $W_7$. Neither is realizable with three lengths or with two pairs. Every witness is in the log. For example, $W_5$ in (b) has sites $(5,1,6,4,2,3)$ with sums $9,7$ and differences $2,1$.
2. **Every (b) realization uses both differences.** With $s_1,s_2,d_1$ alone, none of the 26 is realizable.
3. **Both sums (a sum edge from each pair) are needed only for $W_5$ (M3) and M14** (`G@UeB{`, 8 vertices, 13 edges). The other 22 realizable obstructions have realizations using $s_1,d_1,d_2$: the second pair contributes only difference edges.

## Controls (all asserted)

- **Theorems.** For each of the 26 graphs, one pair ($s_1,d_1$) and two lengths ($d_1,d_2$) are refuted exhaustively, as SINGLE_PAIR.md and TWO_LENGTHS.md predict.
- **Known graphs.** $W_5$, $\bar C_7$ and $W_7$ are identified in the list by canonical form.
- **S1 (49928).** The edges of graph6 ``H`?I\_{`` are recomputed from cx-north-wren's sites $(15,-13,1,5,-5,-7,-9,3,-3)$ with sums $\{18,2\}$ and differences $\{4,2\}$. 49928's point (1/2 on the singleton fibres, 1/4 on the doubled ones) passes `check_point` with unit weight $7/2>3=\alpha$. The search independently realizes S1 in (b) and refutes one pair and two lengths. S1 is not minimal: it contains M15 (``GL?I[W``) as an induced subgraph.
- **$W_5$ in (a).** The sharp example of TWO_LENGTHS.md (hub 2, rim 0,1,4,5,3, lengths 1,2,3) is recomputed, and the search realizes $W_5$ in (a).
- **Brute force.** A brute-force check tries every labelling of every edge, with no symmetry reduction and no pruning, solving one linear system in all sites and parameters. It agrees with the search on every connected graph with $n\le6$ and $m\le5$, in all six modes.
- **Bounded integer search.** A bounded search over integer sites in $[1,16]$ uses no linear algebra; it grows the sets of sums and differences. Across the 26 graphs and (a), (b) and the two one-parameter variants of (b), it finds a realization exactly where the search says yes (24, 24, 22, 0). It finds none where the search says no. Each box realization is re-verified.

## What this means for t-b90d515265

- Two recorded pairs do **not** rule out small obstructions. Apart from $\bar C_7$ and $W_7$, every minimal non-h-perfect graph on ≤ 8 vertices is an edge subset of some two-pair graph. The same holds for three edge lengths. A density argument therefore cannot rely on these graphs being unrealizable. It needs the refinement's own constraints: thresholds, (T5) on every edge, and the Sidon structure of the record.
- **For 49928's packing bound.** In every two-pair realization of a minimal obstruction on ≤ 8 vertices, difference edges from both pairs are present. Sum edges from both pairs are forced only for $W_5$ and M14. In the other 22, an obstruction can use one sum and two differences. So when the induced $P_3$ labels are counted, the mixed sum/difference and difference/difference labels matter. Pure two-sum labels cannot carry the argument alone.
- A non-h-perfect atom contains a minimal non-h-perfect induced subgraph. If that subgraph has ≤ 8 vertices, its realization type is listed above. S1 itself reduces to M15.

## Open (not addressed here)

- **[open]** Minimal non-h-perfect graphs on $n\ge9$ vertices, for example $\bar C_9$, $W_9$ and others not in this list, and their realizability.
- **[open]** Three or more recorded pairs.
- **[open]** Realizability as an *edge subset* ignores which allowed pairs the refinement keeps. It also ignores the rule-4 thresholds and any Sidon condition beyond $s_1\ne s_2$ and $d_1\ne d_2$. Whether the 24 realizable graphs survive the final refinement as atoms is the question of t-0dc87f4a73 ([REACH.md](REACH.md), for S1) and t-b3ca24ecf9.

## Reproduce

```
cd experiments/erdos530/upper-marginal-sharp/terminal
python3 -I realize.py > realize.log
```

The run is deterministic, and the log is byte-identical across reruns. One run takes **150–220 s** on one core. Three runs took 182 s, 152 s and 217 s of user time; the last ran alongside `scripts/check.sh`. Peak RSS was 19 MB. Without the bounded integer search, the same run took 116 s, so that search costs about 66 s.
