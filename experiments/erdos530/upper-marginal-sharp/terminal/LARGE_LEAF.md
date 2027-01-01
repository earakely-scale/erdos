# LARGE_LEAF: as K → ∞ only leaves with |U| ≍ √K·m matter, and few labels carry their popular edges

Erdős #530, BOUND P9el, task t-abcf09d96a. It narrows the deletion hypothesis of [CONDITIONAL](CONDITIONAL.md). **No unconditional bound for #530 changes: the constant stays √(2/3).**

Labels: **[paper proof]** is proved here, **[cited: file §]** is proved in the named file, **[exact computation]** is asserted by [large_leaf_check.py](large_leaf_check.py) ([log](large_leaf_check.log)), **[open]** is not proved.

**Results.**
1. **[paper proof]** At retention q = 1/K, leaves with |U| ≤ δ√K·m cost at most δ in the coefficient. All leaves have |U| < (2√2 + o(1))√K·m. So only the band δ√K < |U|/m < 2√2·√K + o(1) matters, for each fixed δ > 0 (Theorem 1).
2. **[paper proof]** If every edge lies in at most T′ additive four-sets of U and LT′ = o(m), then |U| ≤ (1 + o(1))m, so the leaf is harmless (Theorem 3).
3. **[paper proof]** With u = |U|/m > 2, the average degree is at least (u² − 4)/6 − o(1), and at most (16 + o(1))L²/(u² − 4) labels carry half of Σ_λ e_λ² (Theorem 4). Both constants are twice as good as in the task's sketch.
4. **[paper proof]** After deleting at most (C/(u² − 4)³ + o(1))·m vertices, any two vertices joined by at most three popular edges are adjacent (Theorem 5). On the band, this deletion is harmless as K → ∞.
5. **[paper proof]** The popular-label edges themselves need **not** become a disjoint union of cliques after o(m) deletions, even when G is one (§6). Whether each popular component becomes a clique **of G** is **[open]** (§7).

## 1. Setting, and item 1: small leaves are harmless

m = √M and L = ⌈m^{1/8}⌉. A *leaf* is a terminal graph G on U ⊆ [1, M] of the final refinement, with n = |U| = um and final thresholds T₃ = 8L², T₄ = 16L². The number K is fixed while m → ∞, and K → ∞ last. Used facts: maximum degree Δ ≤ L − 1 (T1); at most Q₄ = o(m²) additive four-sets of U are edge-free (T2); u is bounded in terms of the target density. [cited: [NOTES](NOTES.md) §1]

An *additive four-set* is a set of four distinct integers with a + b = c + d for some labelling. A *label* λ is a sum s or a difference d > 0. Let r_λ be the number of pairs of U with label λ, e_λ the number of edges among them, and h_λ = r_λ − e_λ. Every pair has exactly one sum and one difference, so Σ_λ e_λ = 2|E|.

**Theorem 1 [paper proof].** Suppose that for every δ > 0 there are arbitrarily large K such that, at q = 1/K and every k > √c + δ√q with c = q/(2 − q), for all large m every leaf with |U| > δ√K·m has a set X with |X| ≤ δ√K·m and G − X h-perfect. Then limsup ℓ(N)/√N ≤ 1/√2.

*Proof.* Put ε = δ√K = δ/√q, so √c + qε = √c + δ√q. If |U| ≤ εm, take X = U, since the empty graph is h-perfect. So (DEL_ε) holds at (q, k) for every k > √c + qε. CONDITIONAL Theorem 1 gives limsup ≤ 1/√(2 − q) + ε√q = 1/√(2 − q) + δ. Let K → ∞, then δ → 0. ∎

- **Fixed C.** If C does not depend on K, leaves with |U| ≤ Cm are harmless, because C ≤ δ√K for large K. The same holds for C_K = o(√K).
- **Top of the band.** |U| ≤ (2/k + o(1))m [cited: CONDITIONAL §0] and k > √c = 1/√(2K − 1), so u < 2√(2K − 1) + o(1) < 2√2·√K + o(1).
- "h-perfect" can be weakened as in CONDITIONAL §2.

## 2. Item 2: many additive four-sets

Let N₄ be the number of additive four-sets in U, A₃ the number of 3-term progressions in U, and C = n(n − 1)/2.

**Lemma 2 [paper proof], [exact computation].**
- (a) N₄ = Σ_s C(r_s, 2), and 2N₄ + A₃ = Σ_d C(r_d, 2).
- (b) A₃ ≤ (n − 1)²/4 and A₃ ≤ n + N₄.
- (c) N₄ ≥ C²/(2(2M − 3)) − C/2, and N₄ ≥ C²/(4(M − 1)) − C/4 − (n − 1)²/8.

*Proof.*
- (a) Two different pairs with one sum are disjoint, and a four-set a < b < c < d splits into two pairs of equal sum only as {a, d}, {b, c}. Two different pairs with one difference either share a point, and form a 3-term progression (each arises once), or form a four-set. The four-set above has exactly two equal-difference pairings, b − a = d − c and c − a = d − b, with different differences since b ≠ c.
- (b) The middle term is the i-th smallest element of U for some i, and then there are at most min(i − 1, n − i) progressions. These sum to ⌊(n − 1)²/4⌋. Also A₃ = Σ_{a∈U} r_{s=2a} ≤ Σ_{a∈U} (1 + C(r_{2a}, 2)) ≤ n + N₄.
- (c) Cauchy–Schwarz: there are at most 2M − 3 sums and M − 1 differences, and each family of r's adds up to C. ∎

So N₄ ≥ (u²(u² − 4)/16 − o(1))m², from either form.

**Lemma 2′ (windows) [paper proof], [exact computation].** For 2 ≤ w ≤ M let S_w = Σ_{0<d<w} (w − d)r_d. Then S_w ≥ (wn)²/(2(M + w − 1)) − wn/2, and 3N₄ + n ≥ S_w(2S_w − w(w − 1))/(2w(w − 1)²).

*Proof.* The M + w − 1 windows of w consecutive integers that meet [1, M] contain each point w times and each pair at distance d < w exactly w − d times. Cauchy–Schwarz over windows gives the first bound. The weights w − d add up to w(w − 1)/2, so Σ (w − d)r_d² ≥ 2S_w²/(w(w − 1)), and Σ (w − d)C(r_d, 2) ≥ S_w(2S_w − w(w − 1))/(2w(w − 1)). The left side is at most (w − 1)(2N₄ + A₃) ≤ (w − 1)(3N₄ + n). ∎

**Corollary [paper proof].** If n = O(m) and N₄ = o(m²), then u ≤ 1 + o(1). *Proof.* Fix 0 < η ≤ 1 and w = ⌈ηM⌉. Then S_w ≥ (η²u²/(2(1 + η)) − o(1))M² and w(w − 1) ≤ (η² + o(1))M². If u² ≥ 1 + 2η for arbitrarily large m, Lemma 2′ gives N₄ ≥ c(η)M there, a contradiction. ∎

## 3. Item 3: bounded edge loads

**Theorem 3 [paper proof].** Suppose every edge of a leaf lies in at most T′ additive four-sets of U.
- If LT′ = o(m), then u ≤ 1 + o(1).
- If LT′ ≤ κm, then u ≤ 2 + 2κ^{1/3} + o(1).

So the leaf is harmless in the first case, and also in the second when κ = κ_K = o(K^{3/2}).

*Proof.* A four-set of U is edge-free or contains one of at most nL/2 edges. So N₄ ≤ Q₄ + nLT′/2 = o(m²) + uκm²/2. In the first case use the Corollary. In the second, Lemma 2 gives u(u² − 4) ≤ 8κ + o(1) when u > 2, and u(u² − 4) = (u − 2)u(u + 2) ≥ (u − 2)³. Harmlessness is Theorem 1. ∎

T′ counts all four-sets of U through the edge. The refiner bounds loads only for nonedges, so this is a real hypothesis.

## 4. Item 4: a few labels carry the square sum

**Lemma 3 [cited: [BARRIER](BARRIER.md) §2 Lemma 2; paper proof for differences].** h_λ ≤ H := 68L² for every label.
*Proof.* BARRIER's Lemma 2 bounds a family of pairwise disjoint nonedges of U with one label by B = T₄ + 2Δ + 2(T₃ − 1) ≤ 32L² + 2L − 4 ≤ 34L². Pairs with one sum are disjoint. Pairs with one difference d form paths x, x + d, x + 2d, …, which split into two matchings, so h_d ≤ 2B. ∎

**Theorem 4 [paper proof].** Let u > 2 be bounded away from 2, and put Σ₂ = Σ_λ e_λ².
- (a) N₄ − Q ≤ Σ_λ (e_λr_λ − e_λ(e_λ + 1)/2) ≤ Σ_λ e_λr_λ, where Q is the number of edge-free four-sets.
- (b) Σ₂ ≥ 2(N₄ − Q) − 4H|E| ≥ (u²(u² − 4)/8 − o(1))m².
- (c) The average degree is at least (u² − 4)/6 − o(1).
- (d) Call λ *popular* if e_λ ≥ θ := Σ₂/(2nL). Popular labels carry at least Σ₂/2, there are at most ρ := 2n²L²/Σ₂ ≤ (16 + o(1))L²/(u² − 4) of them, and θ ≥ (u(u² − 4)/16 − o(1))·m/L.

*Proof.*
- (a) An edge of a four-set lies in one of its three pairings into two pairs with a common label. For each λ, the pairs of label-λ pairs that contain an edge number C(r_λ, 2) − C(h_λ, 2) = e_λr_λ − e_λ(e_λ + 1)/2.
- (b) That summand equals e_λh_λ + e_λ(e_λ − 1)/2 ≤ He_λ + e_λ²/2. Sum, using Σ e_λ = 2|E|. Here H|E| ≤ 68L²·nL/2 = O(m^{11/8}), Q ≤ Q₄ = o(m²), and Lemma 2 bounds N₄.
- (c) A sum label has e_s ≤ n/2 and a difference label has e_d ≤ n, so Σ₂ ≤ |E|·3n/2. Hence 2|E|/n ≥ 4Σ₂/(3n²).
- (d) Unpopular labels contribute less than θ·Σ e_λ ≤ θnL = Σ₂/2. The number of popular labels is at most nL/θ. ∎

On the band of Theorem 1 the average degree is therefore at least (δ²K − 4)/6 − o(1), of order K.

**Lean (P9gd), for every subset of the leaf.** [SubsetDegree.lean](../../../../ErdosSwarm/Erdos530Marginal/SubsetDegree.lean) proves a form of (c) for every set X of live sites, with 1/12 in place of 1/6. For each ε > 0 and all large M, every such X in every final leaf satisfies |X|³ ≤ m²(12·D(X) + 4|X|) + ε·m³, where D(X) is the degree sum of G[X] (`card_cube_le_of_mem_leavesT`). So a set whose induced graph has average degree at most d has at most √(12d + 5)·m sites (`card_le_of_degree_le`), and a set of at least u·m sites has average degree at least (u² − 5)/12 (`le_degreeSum_of_card_ge`). In the deletion hypothesis of Theorem 1 one may therefore assume that every set of at least δ√K·m live sites has average degree at least (δ²K − 5)/12 inside the set (`limsup_le_of_deletion_spread`). The paper's constant 1/6 is not Lean-checked. These are lower bounds on edges: they do not bound the size of a leaf or its number of edges from above, and the deletion hypothesis remains open.

**What is not claimed.** Popular labels carry half of the square sum, not almost all edges. A leaf may have many edges with unpopular labels, and nothing here controls them. The words "almost all edges" in the task's title are not proved.

## 5. Popular paths close up

**Theorem 5 [paper proof].** Let j ≥ 1. The number of nonadjacent pairs {x, z} ⊆ U, x ≠ z, joined by a walk of j popular edges is at most (2ρ)^jH. So there is X ⊆ U with

  |X| ≤ (2ρ + 4ρ² + 8ρ³)H ≤ (C/(u² − 4)³ + o(1))·m,  C = 8·16³·68 = 2,228,224,

such that in G − X any two distinct vertices joined by at most three popular edges are adjacent in G.

*Proof.* A step along a popular sum s is x ↦ s − x, and along a popular difference d it is x ↦ x ± d. So there are at most 2ρ step maps and at most (2ρ)^j composites, each of the form x ↦ c − x or x ↦ x + c. The endpoints of a walk with a given composite have the label c or |c|, and at most H nonadjacent pairs have a given label by Lemma 3. Delete one endpoint of every such pair for j = 1, 2, 3. A popular walk in G − X is a popular walk in G, so its endpoints were not a deleted pair. The terms j = 1, 2 are O(L⁴) + O(L⁶) = O(m^{3/4}), and L⁸ = (1 + o(1))m. ∎

- For j ≤ 2 alone, O(m^{3/4}) = o(m) deletions suffice. So no induced three-vertex path of G has two popular edges after o(m) deletions.
  **Lean (P9gg).** [PopularClique.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularClique.lean) proves this for paths of exactly two popular edges, with any threshold θ in place of the one in Theorem 4(d). Call an edge popular if at least θ ordered pairs of adjacent live sites share its difference or its sum. In a final leaf with n live sites, at most 560·n²·L⁴/θ² sites have two popular neighbours that are not adjacent (`sq_mul_card_popularBad_le`), and every other site forms a clique with its popular neighbours (`isClique_insert_popularNbrs`). If |U| = O(m) and θ/m^{3/4} → ∞, these are o(m) sites (`eventually_card_popularBad_le`). Here the exceptional sites are the middle vertices of the paths, not endpoints as in Theorem 5. Unpopular edges are not controlled, and no bound for #530 changes.
  **Lean (P9gi).** [LargeCliques.lean](../../../../ErdosSwarm/Erdos530Marginal/LargeCliques.lean) combines P9gd with P9gg. A set of n live sites has at most 2nL(θ + 140L²) additive four-sets that contain an edge but no popular edge (`card_edgeFree_popular_le`). So if θ/m^{7/8} → 0, the P9gd bound |X|³ ≤ m²(12·D(X) + 4|X|) + ε·m³ holds with D(X) counting only popular edges (`card_cube_le_popular`), and at most √(12D + 5)·m live sites have at most D popular neighbours (`card_popularDegree_le`). With θ = ⌈m^{13/16}⌉ both this and P9gg apply. So for every ε > 0 and all large M, if |U| = O(m), then for every D at most (√(12D + 5) + ε)·m live sites lie in no clique of G with at least D + 2 live sites (`card_smallCliqueSites_le`), and a leaf without such a clique has at most that many live sites (`card_live_le_of_no_clique`). In the deletion hypothesis of Theorem 1 one may therefore assume that all but δ√K·m live sites lie in cliques of at least δ²K/48 live sites (`limsup_le_of_deletion_cliques`). The cliques of different sites may overlap, and edges between them are not controlled. So (P1), (P2) in §7 and the deletion hypothesis remain open, and no bound for #530 changes.
  **Lean (P9gj).** [CliquePartition.lean](../../../../ErdosSwarm/Erdos530Marginal/CliquePartition.lean) turns P9gg into a partition of the whole leaf. Take a maximal set I of non-exceptional sites without popular edges. Every other non-exceptional site joins a popular neighbour in I, and each exceptional site is a class of its own, so all classes are cliques of G (`exists_cliquePartition`). If θ/m^{7/8} → 0, a set of live sites without popular edges has at most (1 + ε)·m sites for all large M (`card_le_of_popular_indep`). With θ = ⌈m^{13/16}⌉: for every ε > 0 and all large M, if |U| = O(m), then U splits into at most (1 + ε)·m cliques of G (`exists_cliquePartition_card_le`). So on the band of Theorem 1 the average clique of the partition has at least δ√K/(1 + ε) sites, and in the deletion hypothesis one may assume such a partition (`limsup_le_of_deletion_partition`). Edges between different cliques are not controlled. So (P1), (P2) in §7 and the deletion hypothesis remain open, and no bound for #530 changes.
- For j = 3 the deletion is a constant times m. On the band the constant is at most C/(δ²K − 4)³ → 0, so it is harmless by Theorem 1.
  **Lean (P9gk).** [PopularPath.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularPath.lean) proves this for j = 3 with a free threshold θ. In a final leaf with n live sites, at most 1120·n³L⁵/θ³ sites v have popular edges av, vw, wb with a ≠ b not adjacent (`cube_mul_card_popularPathBad_le`). So for a popular edge between two sites that are not exceptional, here or in P9gg, the popular neighbours of both ends together form one clique (`isClique_popularNbrs_union`). With θ = ⌈c·m^{7/8}⌉ and |U| ≤ A·m there are at most 35840·(A/c)³·m such v, and at most √(48D + 512c + 20)·m live sites have at most D popular neighbours. The proof of the conditional theorem needs its hypothesis only for hosts of at most 10√K·m sites (`limsup_le_of_deletion_band_host`). With c = √K this gives, for every δ > 0 and all large K: outside at most δ√K·m sites, every live site has at least δ²K/200 popular neighbours and forms a clique with them, and the two neighbourhoods of a popular edge form one clique (`exists_pathClosed`). In the deletion hypothesis one may assume this (`limsup_le_of_deletion_paths`). As in P9gg, the exceptional sites are middle vertices, not endpoints. Paths of four popular edges and unpopular edges are not controlled. So (P1), (P2) in §7 and the deletion hypothesis remain open, and no bound for #530 changes.
  **Lean (P9gl).** [CoreCover.lean](../../../../ErdosSwarm/Erdos530Marginal/CoreCover.lean) uses P9gk to cover a leaf by few disjoint cliques. Take a maximal set I of sites that are not exceptional and have pairwise disjoint popular neighbourhoods. Any other such site v has a common popular neighbour with some i in I, so v is adjacent to every other popular neighbour of i (`PathClosed.exists_coreCover`). For all a, δ > 0 and all large K, if the host has at most a√K·m sites, then at most 200a·m/(δ²√K) disjoint cliques of at least δ²K/200 live sites are enough: all but δ√K·m live sites are adjacent to all other sites of one of them (`exists_coreCover`). So one site from each clique dominates all but δ√K·m live sites (`CoreCover.exists_dominating`). In the deletion hypothesis one may assume such a cover, with a = 10 (`limsup_le_of_deletion_cores`). Two sites covered by the same clique need not be adjacent, since popular paths between them can have four edges. So (P1), (P2) in §7 and the deletion hypothesis remain open, and no bound for #530 changes.
- For j = 4 the same count gives O(L¹⁰) = O(m^{5/4}), which says nothing.

## 6. The literal clique statement fails

**Proposition 6 [paper proof], [exact computation for small v, p].** Fix u > 0. For all large m there is a graph G on n = (u + o(1))m sites of [1, M] with Δ < L, no edge-free additive four-set, and at most L nonedges per label, that is a disjoint union of cliques, but whose popular-label edges form a union of cliques only after at least (1/12 − o(1))n deletions.

*Proof.* Let p = ⌊L/2⌋, v = ⌊um/p⌋, and let P be a prime with v ≤ P ≤ 2v. Put R = 2p, a_i = 2Pi + (i² mod P) for 0 ≤ i < v, and let block i be {1 + Ra_i + j : 0 ≤ j < p}. Make every block a clique. The a_i are Sidon including doubles [cited: [DENSITY](DENSITY.md), "The blocks and the Sidon target"].
- *Range.* The largest site is at most 2p·2P² + p ≤ 16pv² + p ≤ 16u²M/p + p ≤ M for large m.
- *Four-sets.* Offsets have sums below R, so in x + y = x′ + y′ both sides use the same two blocks. Hence every four-set lies in one block or has two sites in each of two blocks, and it contains an edge.
- *Nonedges.* A given sum fixes the two blocks and the offset sum, and a given difference fixes the ordered pair of blocks and the offset difference. So at most p ≤ L nonedges share a label.
- *Popular labels.* The difference d < p has e_d = (p − d)v. A sum label has e_s ≤ p/2, since it fixes the block. So Σ₂ = v²p³/3·(1 + O(1/p)), as the sums add at most vp³/4, and θ = Σ₂/(2nL) = (1/12 + O(1/p))vp. For large m no sum is popular, and the popular differences are exactly 1, …, J with J = (11/12 + O(1/p))p.
- *Deletions.* In one block, let R′ be the remaining sites, and suppose |x − y| ≤ J defines a union of cliques on R′. Each component has diameter at most J, so at most J + 1 sites. If there are two components, two consecutive elements of R′ differ by more than J, so |R′| ≤ p − J ≤ J + 1. So at least p − 1 − J = (1/12 − o(1))p sites of each block are deleted. ∎

G is h-perfect and needs no deletion. So the right question is about adjacency in G, as in Theorem 5. We do not claim that G is a refiner output.

## 7. The two "Then" questions

**Which host families are irrelevant as K → ∞?**

| Family | Reason | Status |
|---|---|---|
| Block layouts with DENSITY3's (H3), T′ = O(L²): DENSITY, DENSITY2, DENSITY2_TIES, and the cross-edge layouts of DENSITY4_CROSS | LT′ = O(L³) = o(m), Theorem 3. Only (H3) is used, not (H1) or (H2) | [paper proof], with T′ ≤ T + O(L) [cited: [DENSITY3](DENSITY3.md), [DENSITY4_CROSS](DENSITY4_CROSS.md)] |
| [DENSITY](DENSITY.md), [DENSITY2](DENSITY2.md), DENSITY2_TIES, directly | \|U\| = O(m^{3/4}) or O(m^{19/24}) | [cited] for DENSITY2 and TIES, (T0); for DENSITY from its count of bounded blocks |
| [HEAVYDENSE2](../../upper-terminal-hperfect/HEAVYDENSE2.md) wheel sets | X is Sidon, so \|X\| ≤ (1 + o(1))m; helper sites are not treated there | [cited] for X only |
| [HEAVYDENSE4](../../upper-terminal-hperfect/HEAVYDENSE4.md) host | p² ≍ m^{4/5}; the wheels have p(p − 1) sites and the helpers at most (T₄ + 4)·6p = O(m^{13/20}) | [paper proof] from its §1 |
| Padded Möbius hosts, [MOBTERM_LK](../../upper-terminal-hperfect/MOBTERM_LK.md) at L ≥ L₀(k) | \|U\| ≤ (2W_k + 1) + 128L² + 1 with W_k ≤ (L/8)^{3/2}, so \|U\| = O(L²) = O(m^{1/4}). Edges inside the core do not matter | [paper proof] from its §4 |

**[open]** Not settled here: general class-𝓛 layouts of HEAVYDENSE with heavy stray loads, and the DENSITY4_* variants other than DENSITY4_CROSS, which we did not check one by one. A variant is covered as soon as it satisfies (H3) with T′ = o(m/L), or |U| = O(m) with a constant independent of K.

None of the settled families is a counterexample to the deletion hypothesis at large K. A counterexample needs u of order √K, hence average degree of order K.

**Do the popular edges become disjoint cliques?** Literally no (§6). In G, Theorem 5 closes popular paths of length at most 3. What remains:

- **[open] (P1)** Fix δ > 0. For large K, does every leaf in the band have X with |X| ≤ δ√K·m such that any two vertices in one component of the popular graph of G − X are adjacent in G? By Theorem 5 this can fail only through vertices at popular distance at least 4 in G − X. The exact obstacle is the count of composites: (2ρ)⁴H is of order L¹⁰, against the L⁸ ≈ m vertices available. It would suffice that after such a deletion every popular component has popular diameter at most 3.
  **Lean (P9gm), for bounded average degree.** [PopularComponent.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularComponent.lean) answers (P1) with yes for leaves whose average degree is at most a constant D, which may depend on K and δ but not on M. Put θ = ⌈c·m⌉. Then at most 2DA/c labels are popular in a leaf with |U| ≤ A·m, so popular walks of at most R steps have boundedly many composite labels, and only O(L²) sites reach two distinct nonadjacent sites by such walks (`card_walkBad_le`). If such a walk does not exhaust the component, its start has at least R neighbours, and at most DA·m/R sites do. So for 128·A·D·c ≤ 1, every d and every ε > 0, all but (√(48d + 24) + ε)·m live sites lie in popular components that are cliques of G with at least d + 2 sites (`exists_componentCliques`). In the deletion hypothesis one may assume this for all leaves of average degree at most D(K), for any function D (`limsup_le_of_deletion_components`). For average degree growing with M, (P1) stays open. So do (P2), also for bounded average degree, and the deletion hypothesis, and no bound for #530 changes.
  **Lean (P9gn), for small powers of m.** [PopularBall.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularBall.lean) treats average degrees that grow with M. Fix R and let the average degree be at most D with D^R ≤ m^{1/8}. Put θ = ⌈m/(128AD)⌉. Then at most 256A²D² labels are popular in a leaf with |U| ≤ A·m, so pairs of popular walks of at most R steps have O(D^{4R}) = O(m^{1/2}) composite labels, and only O(m^{3/4}) sites reach two distinct nonadjacent sites by such walks. So for every d and every ε > 0, all but (√(48d + 24) + ε)·m live sites have more than d popular neighbours, and the sites at popular distance at most R from them form a clique of G (`exists_ballCliques`). Hence popular walks of at most 2R edges have equal or adjacent ends unless their middle vertex is exceptional (`BallCliques.adj_of_length_le`), and the popular component of any other site with fewer than R neighbours is a clique (`BallCliques.isClique_component`). In the deletion hypothesis one may assume this with R any function of K (`limsup_le_of_deletion_balls`). For R = 2 this covers paths of four popular edges, but only for average degree at most m^{1/16}, while degrees in a final leaf can be as large as L ~ m^{1/8}. Longer paths, and so (P1), stay open when the average degree grows with M. So do (P2) and the deletion hypothesis, and no bound for #530 changes.
  **Lean (P9gq), a threshold below m.** [PopularPower.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularPower.lean) lowers the popularity threshold to θ_R = ⌈m^{1−1/(8R)}/(128A)⌉. Fix R ≥ 1 and A, ε > 0. For all large M and all hosts of at most A·m sites, P9gn with degree bound m^{1/(8R)} gives its ball conclusion at this single threshold for every final leaf satisfying that bound (`exists_ballCliques_power`). If the average degree is at most a constant D ≥ 0 with 2DA ≤ εR, then at most DA·m/R ≤ (ε/2)·m sites have R or more neighbours. Applying the ball estimate with ε/2 leaves at most (√(48d + 24) + ε)·m exceptional live sites. Each other site lies in a component of the popular graph that is a clique of G with at least d + 2 sites (`exists_componentCliques_power`). Lowering the threshold only adds edges (`popularOn_anti`), so each such clique is a union of completely joined components for any higher threshold. The deletion hypothesis may assume this structure for leaves of average degree at most D(K), for any function D and a radius satisfying 60·D(K) ≤ δR (`limsup_le_of_deletion_components_power`). Edges with both label counts below θ_R remain uncontrolled, and the gain 1/(8R) tends to zero as D grows. (P1) for growing average degree, (P2) and the deletion hypothesis remain open. The unconditional bound stays √(2/3).
- **[open] (P2)** Even given (P1), the edges with unpopular labels can join different popular cliques. Is G − X then h-perfect, or clique-tight in the sense of [CliqueTight.lean](../../../../ErdosSwarm/Erdos530Marginal/CliqueTight.lean), after a further harmless deletion?
  **Lean (P9gp), for average degree growing with M.** [PopularBallJoin.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularBallJoin.lean) extends P9go to the popular balls of P9gn. Fix R ≥ 1 and A, ε > 0. In a final leaf of average degree at most D ≥ 1 on a host of at most A·m sites, put θ = ⌈m/(128AD)⌉ and θ′ = ⌈C′·D^{8R+1}·m^{1/4}⌉. At most 256A²D² labels reach θ and at most 2AD·m/θ′ reach θ′. Choosing C′ in terms of A, R and ε bounds the number of exceptional sites in `joinBad` by ε·m for all sufficiently large M (`exists_card_joinBad_le`). If also D^R ≤ m^{1/8}, then for every d, outside at most (√(48d + 24) + ε)·m live sites the popular balls of radius R are cliques and their centres have more than d popular neighbours. The union of two such balls is a clique whenever an edge between them has a label shared by at least θ′ ordered pairs of adjacent live sites (`exists_joinedBalls`). This also holds for the popular components of two such centres with fewer than R neighbours each in the live graph (`JoinedBalls.isClique_union_components`). The deletion hypothesis may assume this structure for any positive radius function of K and must cover every C′ > 0 (`limsup_le_of_deletion_joinedBalls`). To cover edges below θ we need θ′ < θ, which requires D^{8R+2} < m^{3/4}/(128AC′). Edges with both label counts below θ′ remain uncontrolled, and transitivity of complete joins is unproved. (P1), (P2) and the deletion hypothesis stay open. The unconditional upper bound remains √(2/3).
  **Lean (P9go), for bounded average degree.** [PopularJoin.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularJoin.lean) treats the edges between the clique components of P9gm. Let θ = ⌈c·m⌉ with 128·A·D·c ≤ 1, and give edges a second, much lower threshold θ′. At most 2DA·m/θ′ labels reach θ′, so walks with one such edge and boundedly many popular steps have O(m/θ′) composite labels, and only O(m·L²/θ′) sites reach two distinct nonadjacent sites, one by such a walk and one by a short popular walk (`card_joinBad_le`). For θ′ = ⌈C′·m^{1/4}⌉ with C′ depending on A, D, c and ε this is at most (ε/3)·m. So outside at most (√(48d + 24) + ε)·m live sites the popular components are cliques of at least d + 2 sites, and two of them are completely joined as soon as one edge between them has a label shared by at least θ′ ordered pairs of adjacent live sites (`exists_joinedCliques`). In the deletion hypothesis one may assume this for all leaves of average degree at most D(K), for any function D and every C′ > 0 (`limsup_le_of_deletion_joined`). Edges with labels shared by fewer than θ′ pairs can still join two components partially, and for their number only the trivial bound O(m) is known here. Being completely joined is not shown to be transitive. So (P2) stays open, also for bounded average degree, and so does the deletion hypothesis. No bound for #530 changes.
  **Lean (P9gr), medium labels are transitive.** [PopularLink.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularLink.lean) answers a question left by P9go for bounded average degree: are two components that are both joined to a third one joined to each other? Call z k-linked to v if one gets from v to z along popular edges and at most k edges of a second threshold θ′. Fix k ≥ 1 and put θ′ = ⌈C′·m^{1−3/(8k)}⌉ with C′ depending on A, D, c, ε and k. Then O(m^{3/(8k)}) labels reach θ′, so pairs of k-linked sites have O(m^{3/8}) composite labels, and at most (ε/3)·m sites reach two distinct nonadjacent sites in this way (`card_linkBad_le`). So for all but (√(48d + 24) + ε)·m live sites v, all sites that are k-linked to v form one clique (`isClique_linked`, `exists_linkedCliques`). For k = 1 and θ′ = ⌈C′·m^{5/8}⌉: if edges popular for θ′ lead from the component of v to two other components, then the three together form a clique (`LinkedCliques.isClique_union`). The exponent does not depend on D, unlike in P9gq. In the deletion hypothesis one may assume this for all leaves of average degree at most D(K), for any functions D and k ≥ 1 of K (`limsup_le_of_deletion_linked`). Edges with labels shared by fewer than θ′ pairs are not controlled by this; for thresholds between m^{1/4} and m^{5/8} only P9go is known. So (P2) stays open, also for bounded average degree, and so do (P1) for growing average degree and the deletion hypothesis. No bound for #530 changes.

  **Lean (P9gs), two edges and the product of their loads.** [PopularPair.lean](../../../../ErdosSwarm/Erdos530Marginal/PopularPair.lean) extends P9go for bounded average degree. Lean counts ordered pairs of adjacent live sites, using signed differences and sums. Write e for the number of such pairs and call the count for each label its load. The loads sum to at most 2e, so for T > 0 at most (2e)²/T ordered pairs of labels have load product at least T (`card_heavyPairs_mul_le`). With e ≤ DA·m and θ = ⌈c·m⌉, only O(m²L²/T) sites can reach two distinct nonadjacent targets by short popular walks with one designated edge each whose labels meet this product threshold (`card_pairBad_mul_le`). Choosing T = ⌈C′·m^{5/4}⌉ for sufficiently large C′ bounds this count by (ε/3)·m. For all large M, outside at most (√(48d + 24) + ε)·m live sites, P9go holds and two edges from one popular component to two others completely join the two target components whenever their label loads satisfy s₁·s₂ ≥ C′·m^{5/4} (`exists_pairJoinedCliques`). One load can be below m^{5/8} if the other is large enough. The deletion hypothesis may assume this for leaves of average degree at most D(K), for any function D (`limsup_le_of_deletion_pairJoined`). The pair estimate leaves smaller products uncontrolled. (P1) for growing average degree, (P2) even for bounded average degree, and the deletion hypothesis stay open. The unconditional bound stays √(2/3).

## 8. The check

~~~sh
python3 -IB large_leaf_check.py | cmp - large_leaf_check.log
~~~

It uses the standard library and integers only, and takes about 1 second and 15 MB.
- **Part A:** 600 seeded pairs (U, G), 120 each of random sets, full intervals, block cliques V + {0, g, …, (p − 1)g}, damaged block cliques, and generalized progressions. It asserts Lemma 2, Lemma 2′ at up to six window lengths, Theorem 4 (a), (b) with H = max h_λ, (c), (d) with L = Δ + 1, and the count in Theorem 5 for j ≤ 3. For n ≤ 13 it recounts N₄ and Q over all 4-subsets.
- **Part B:** the host of §6 for three small (v, p) with L = 2p, and the bound J + 1 on the remaining sites against all subsets for p ≤ 11.
- **Part C:** a control in which Theorem 4(b) without its nonedge term is false.

The asymptotic statements are proved on paper only. Lemma 3 uses the refiner's stopping rules and is not tested here.
