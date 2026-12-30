# CLIQUE_COVER: few, nearly disjoint cliques per vertex make the clique rows asymptotically tight

Task t-1402a5b93a (P9ek), for the conditional 1/√2 theorem of [CONDITIONAL.md](CONDITIONAL.md) (t-b90d515265).

**Results.**
1. **(L) is true** (§1). If cliques cover all edges of G, each vertex lies in at most r of them and two of them share at most weight κ, then every x ≥ 0 satisfying their rows is within a factor 1 + η of STAB(G), with an explicit κ(r, η) > 0. The proof is self-contained: it runs a random greedy process and uses no hypergraph edge-colouring theorem.
2. **Some bound on the overlap is needed** (§2). C₅ with vertices replaced by t-cliques has r = 2 and needs the factor 5/4 at δ = 1/(2t).
3. **Line graphs of simple graphs: η(δ) = δ** for every δ, with equality on K_{2m+1} at δ = 1/(2m) (§3).
4. What this leaves for the final leaves of the refinement is stated as an **[open]** question (§4).

**No unconditional #530 bound changes. The constant stays √(2/3).** Section 4(a) links to the Lean proof of the dense-core reduction.

Labels: **[paper proof]** is proved here; **[cited]** is proved in the named file; **[exact computation]** is `clique_cover_check.py` (log `clique_cover_check.log`); **[open]** is not proved.

Notation: x(S) = Σ_{v∈S} x_v. STAB(G) is the convex hull of the indicators of independent sets. It is closed downwards in the nonnegative orthant, so it is enough to find a random independent set I with P(v ∈ I) ≥ x_v/(1+η) for every v.

## 1. The theorem

**Theorem A [paper proof].** Let G be a finite graph, r ≥ 2, 0 < κ < 1 and λ ≥ 0. Let 𝒬 be a family of distinct cliques of G, with every vertex in at most r of them. Let x ∈ [0,1]^V satisfy
- (i) x(Q) ≤ 1 for every Q ∈ 𝒬;
- (ii) x(Q ∩ Q′) ≤ κ for all distinct Q, Q′ ∈ 𝒬;
- (iii) for every v, the neighbours u of v such that no Q ∈ 𝒬 contains both u and v have total weight at most λ.

Then for every T > 0 there is a random independent set I of G with, for every v,

  P(v ∈ I) ≥ x_v · (1 − f(T) − 2r²κT²e^{2(r−1)T} − λT²),  f(t) = (1 + (r−1)t)^{−1/(r−1)}.

**Corollary (L), explicit [paper proof].** Given r ≥ 2 and η > 0, put θ = η/(1+η), T = ((2/θ)^{r−1} − 1)/(r−1) and

  κ(r, η) = θ / (8r²T²e^{2(r−1)T}),  λ(r, η) = θ / (4T²).

If (i)–(iii) hold with these κ and λ, then x/(1+η) ∈ STAB(G).
In particular, let 𝒬 cover all edges, let two cliques share at most s vertices, let x ∈ [0,δ]^V and let max(1,s)·δ ≤ κ(r, η). Then (ii) holds, and (iii) holds with λ = 0. This is (L). For r = 1 use r = 2.

*Proof of the corollary.* f(T) = θ/2, and the other two losses are at most θ/4 each. So P(v ∈ I) ≥ x_v(1 − θ) = x_v/(1+η). Also κ(r, η) < 1, since T ≥ 2/θ − 1 > 1. If all x = 0 there is nothing to prove. ∎

Remarks.
- (ii) bounds the weight of the overlaps, not their size, and Theorem A assumes nothing about single weights x_v ≤ δ.
- (iii) allows edges outside the cliques. In the box [0,δ]^V, up to λ/δ uncovered edges at every vertex are harmless.
- The rate is poor: κ is exponentially small in η^{−(r−1)}. For line graphs (r = 2) §3 gives η = δ. No attempt was made to optimize.
- The route suggested in the task, edge-colouring a hypergraph by Pippenger–Spencer (1989), is therefore not used. **No external theorem on hypergraphs is cited, and that 1989 statement was not checked.** The only outside facts are standard ones on Poisson processes (independence, the Mecke formula, compensators).

### Proof of Theorem A

**Step 1, normalization.** Vertices with x_v = 0 may be dropped.
- If v lies in no clique, add the clique {v}. It meets no other clique.
- If v lies in exactly one clique Q, replace it by n twins of weight x_v/n ≤ κ, adjacent to each other and to all neighbours of v, all of them in Q. At most one twin is ever chosen, and choosing one means choosing v, so the probabilities add up. (i)–(iii) are unchanged.
- If v lies in two cliques, x_v ≤ κ by (ii).

So x_v ≤ κ for every v.

**Step 2, padding.** Enlarge the family to a countable one, 𝒬∞ on V∞ ⊇ V, in which every clique has weight exactly 1 and every vertex lies in exactly r cliques. To do so, repeat two operations for ever: give a clique of weight below 1 finitely many new private vertices of weight at most κ; give a vertex in m < r cliques r − m new cliques, each starting as that vertex alone. A new clique meets any other clique in at most one vertex, so x(Q ∩ Q′) ≤ κ still holds for distinct cliques. Each clique is finite. Call two vertices *in conflict* if they share a clique of 𝒬∞. Two vertices of V in conflict share a clique of 𝒬.

**Step 3, the process.** Give each v ∈ V∞ an independent Poisson process of rate x_v on [0,T], and write (v,t) for its points. Almost surely all times are distinct. Accept (v,t) iff every clique of v is *free* at time t, meaning that no point (u,t′) with u in that clique and t′ < t was accepted.
- *This is well defined.* Whether (v,t) is accepted depends only on the points reached from it by chains decreasing in time, in which consecutive vertices share a clique (or are equal). Each vertex has conflict weight at most r, so the expected number of such chains of length n is at most (rT)ⁿ/n!. The sum is finite, so almost surely the history of every point is finite.
- A vertex is accepted at most once, and accepted vertices are pairwise not in conflict.

Let I be the set of accepted v ∈ V, minus every v that has a neighbour u ∈ V, not in conflict with v, with a point in [0,T]. Then I is independent in G.

**Step 4, reduction to one probability.** By the Mecke formula, the expected number of accepted points of v is x_v∫₀ᵀ a_v(t) dt, where a_v(t) is the probability that all r cliques of v are free at t. (Adding the point (v,t) does not affect earlier times.) The expected number of points of v is x_vT. The processes of the neighbours in (iii) are independent of that of v, and with probability at most λT one of them has a point. So the deletion in Step 3 costs at most x_vT·λT, and

  P(v ∈ I) ≥ x_v(∫₀ᵀ a_v(t) dt − λT²).

It remains to show a_v(t) ≥ f(t)^r − 2r²κT·e^{2(r−1)T}. Since f′ = −f^r and f(0) = 1, we have ∫₀ᵀ f^r = 1 − f(T), and Theorem A follows.

**Step 5, the ideal tree.** An *item* (Q,τ) asks whether Q is free at time τ. In the ideal tree each item has its own fresh Poisson points (u,t′), u ∈ Q, t′ < τ, with rates x_u, independent of all other items. Each point creates r − 1 child items (Q′,t′), one for each clique Q′ ≠ Q of u. A point is accepted iff its item is free at t′ and its r − 1 children are free. An item is free at τ iff none of its points is accepted.
- Every clique has weight 1, so P(item free at τ) = g(τ) does not depend on Q. While the item is free, points whose r − 1 children are all free arrive at rate g(t′)^{r−1}, independently of the past. Hence g(τ) = exp(−∫₀^τ g^{r−1}), that is g′ = −g^r and g(0) = 1, so g = f.
- Starting from the r items (Q,t), Q ∋ v, all are free with probability f(t)^r.
- Let M be the total number of items for this start. Read backwards in time, the count is a branching process with r initial individuals, in which each individual produces r − 1 new ones at rate 1. With k = r − 1, (E M)′ = kE M and (E M²)′ = 2kE M² + k²E M. So E M² = (r² + kr)e^{2kt} − kre^{kt} ≤ 2r²e^{2(r−1)T}.

**Step 6, coupling.** Explore the ideal tree from the r items of v while reading its points from the real process where possible.
- Always process a waiting item with the largest τ. Children have smaller times than their parent, so the processed times never increase.
- In an item (Q,τ), reveal the points in time order. For u ∈ Q, use the real points of u if no earlier processed clique contains u, and an independent copy otherwise. By independence this produces exactly the law of the ideal tree.
- A clique is *seen* once an item for it exists, processed or not. Seen cliques include those created by earlier points of the current item. Call a revealed point (u,t′) of the item (Q,τ) *bad* if u lies in a seen clique other than Q.

*If no point is bad, the ideal answers are the real ones.*
- All items have distinct cliques. The r initial ones are distinct, and a child clique Q′ ∋ u, Q′ ≠ Q, was not seen before (u,t′), or that point would be bad.
- For each item (Q,τ), the ideal points are exactly the real points on Q before τ. This is clear for u ∈ Q read from the real process. Now suppose u lies in an earlier processed clique, and let (Q₁,τ₁) be the first item with u ∈ Q₁. The copy of u gives no point in (Q,τ), since such a point would be bad. Suppose the real u had a point t′ < τ. Since τ ≤ τ₁, it was revealed in (Q₁,τ₁). It was not bad, so Q was not yet seen, and it created the item (Q,t′). Cliques have only one item, so τ = t′, a contradiction. So the real u has no point before τ either.
- The recursion for "free" in Step 5 is then the definition in Step 3. (The parent point of (Q,τ) has time exactly τ, so it does not count. Points of v itself before t would be bad, because v lies in r ≥ 2 seen cliques.)

*Bad points are unlikely.* When S cliques are seen, bad points of the current item (Q,τ) arrive at rate at most Σ x(Q ∩ Q′) ≤ κ(S − 1) ≤ κM, summed over the other seen cliques Q′. Each item lasts time at most T and there are M items. By the compensator formula, the expected number of bad points is at most κT·E M² ≤ 2r²κT·e^{2(r−1)T}.

So a_v(t) differs from f(t)^r by at most this amount. ∎

**Checks.** Part C verifies f′ = −f^r and the formula for E M² for r = 2,…,6 as power series, deriving the moments a second way, from the recursion of the tree **[exact computation]**. Part D simulates the process for r = 2, 3 with cliques of 150 vertices of weight 1/150 meeting in single vertices. The accepted shares are within 0.02 of 1 − f(T). This is a seeded sanity check and proves nothing.

## 2. The overlap condition is needed

**C₅[K_t] [paper proof].** Replace each vertex of C₅ by a t-clique and join consecutive classes completely. The five unions of consecutive classes are cliques of size 2t covering all edges. Each vertex lies in r = 2 of them, and two of them share s = t vertices or none. At x ≡ δ = 1/(2t) every clique row is tight, x(V) = 5/2 and α = 2. So x/a ∈ STAB forces a ≥ 5/4. The factor 5/4 suffices: a uniform pair from two nonadjacent classes contains each vertex with probability 2/(5t) = x/(5/4).

Here s·δ = 1/2 for every t. So δ → 0 alone is not enough even at r = 2, and any κ(2, η) for which (L) holds is below 1/2 when η < 1/4. Part A checks t = 1, 2, 3 **[exact computation]**. Lean: the lower bound for every t is `not_approxCliqueTight_blowup` in the module prepared for t-6aad83436f (P9ej), which is not accepted yet.

## 3. Line graphs

**Proposition B [paper proof].** Let H be a simple graph and δ > 0. If x ∈ [0,δ]^{E(H)} has x(edges at v) ≤ 1 for every vertex v, then x/(1+δ) ∈ STAB(L(H)). For δ = 1/(2m) the factor 1 + δ is best possible.

*Proof.* STAB(L(H)) is the matching polytope of H. By Edmonds (1965) it is given by nonnegativity, the vertex rows, and x(E(W)) ≤ j for every W ⊆ V(H) with |W| = 2j+1, j ≥ 1. The vertex rows hold for x, hence for x/(1+δ). For the odd-set rows:
- if 2jδ ≤ 1, then x(E(W)) ≤ δ·C(2j+1, 2) = j(2jδ + δ) ≤ j(1+δ), as H is simple;
- if 2jδ > 1, then the vertex rows give x(E(W)) ≤ (2j+1)/2 = j(1 + 1/(2j)) < j(1+δ).

For equality take H = K_{2m+1} and x ≡ 1/(2m). The vertex rows are tight and x(E) = (2m+1)/2, while a matching has at most m edges. So the factor is at least 1 + 1/(2m) = 1 + δ. ∎

This improves the η = δ/(1−δ) posted in the task's thread. Part B computes the least factor for K₃, …, K₇, the prism, the 5-wheel and the Petersen graph, at x ≡ 1/Δ and at six random rational x each. It does so in two ways, by Edmonds' rows and by an exact LP over all maximal matchings, with primal and dual certificates. The two agree, no factor exceeds 1 + δ, and K₃, K₅, K₇ attain it **[exact computation]**.

## 4. What is left for final leaves as K → ∞

At retention q = 1/K the marginals, after scaling, lie in the box of side δ_K = q(2−q) = (2K−1)/K², and 1/δ_K > K/2. The limit m → ∞ comes first, at fixed K. The conditional theorem prepared in t-6aad83436f (P9ej, not accepted yet) needs the clique rows only up to a factor a_K → 1, after deleting ε_K·m vertices with ε_K/√K → 0.

**[open] Question C (clique covers of final leaves).** Is the following true? For every η > 0 there are r and K₀ such that for every K ≥ K₀ there is ε_K, with ε_K/√K → 0 as K → ∞, so that for each fixed A and all large m, every final leaf G on at most Am sites has a set X of at most ε_K·m vertices and a family 𝒬 of cliques of G − X with
1. every vertex in at most r cliques of 𝒬;
2. |Q ∩ Q′| ≤ κ(r, η)/δ_K for distinct Q, Q′ ∈ 𝒬;
3. at most λ(r, η)/δ_K edges of G − X at each vertex not covered by 𝒬.

By the corollary in §1, a positive answer gives the factor 1 + η on G − X. With the P9ej theorem, letting η → 0 slowly as K → ∞, this would give limsup ℓ(N)/√N ≤ 1/√2. A negative answer would not refute that bound, since these conditions are only sufficient.

**What (T5) says about a vertex that breaks 1–3.** By (T5), every edge is a heavy pair or a record pair **[cited: [NOTES.md](NOTES.md) §1]**.
- **(a) Low degree is harmless [paper proof].** If every subgraph of G − X has a vertex of degree at most ⌊1/δ_K⌋ − 1, then G − X has a proper colouring with ⌊1/δ_K⌋ colours. A uniformly random colour class contains each vertex with probability at least δ_K, so the whole box lies in STAB. An obstruction therefore contains a subgraph of minimum degree at least ⌊1/δ_K⌋ ≥ ⌊K/2⌋.
  **Lean (P9fb).** [DenseCore.lean](../../../../ErdosSwarm/Erdos530Marginal/DenseCore.lean) proves that if (deg v + 1)·δ ≤ a and G − v is (δ, a)-clique-tight, then G is too (`ApproxCliqueTight.of_erase`). For the conditional 1/√2 bound, it therefore suffices to apply the deletion budget once to the largest set W of live sites with (deg_W v + 1)·δ_K > 1 for every v in W. Each such v has more than K/2 − 1 neighbours in W. The deletion hypothesis remains open for |W| > δ√K·m in leaves with a heavily loaded edge (`limsup_le_of_deletion_dense`).
  **Lean (P9ff).** [CliqueCore.lean](../../../../ErdosSwarm/Erdos530Marginal/CliqueCore.lean) restores v whenever some clique Q containing v satisfies min(1, |Q|δ) + |N(v) ∖ Q|·δ ≤ a (`ApproxCliqueTight.of_erase_of_clique`). For δ > 0, if each vertex has at most (a − 1)/δ neighbours outside such a clique, G is (δ, a)-clique-tight regardless of how the cliques overlap (`approxCliqueTight_of_near_cliques`). For the conditional 1/√2 bound, it suffices to handle sets W in which every v has more than (a_K − 1)/δ_K neighbours outside each clique in W containing v (`limsup_le_of_deletion_cliqueDense`). The deletion hypothesis for these sets remains open.
  **Lean (P9fg).** [CherryCore.lean](../../../../ErdosSwarm/Erdos530Marginal/CherryCore.lean) turns this into a count of induced cherries, that is, pairs of non-adjacent neighbours u, w of a centre v. In a set W where no vertex can be restored by the P9ff rule, each v is the centre of n cherries sharing only v, with 1 + 2nδ > a (`CliqueDense.exists_disjoint_cherries`), and of more than (a − 1)/δ cherries in all (`CliqueDense.lt_card_cherriesAt`). So a leaf with at most (a_K − 1)·ε_K·m/δ_K cherries needs at most ε_K·m deletions, and only leaves with more cherries matter for the conditional 1/√2 bound (`limsup_le_of_deletion_cherries`). With ε_K = η√K and a_K = 1 + η the threshold is about η²K^{3/2}m/2. The deletion hypothesis for leaves above it remains open.
  **Lean (P9fj).** [HoleCore.lean](../../../../ErdosSwarm/Erdos530Marginal/HoleCore.lean) doubles this allowance at vertices on no odd hole (chordless cycle of odd length ≥ 5): such a v can be restored whenever some clique Q containing v satisfies min(1, |Q|δ) + |N(v) ∖ Q|·δ ≤ 2a − 1 (`ApproxCliqueTight.of_erase_of_no_oddHole`). The proof writes the point without v as an average of independent sets and applies Kempe swaps to pairs of them. For the conditional 1/√2 bound, it suffices to handle sets W as in P9ff in which, in addition, every v lies on an odd hole of G[W] or has more than 2(a_K − 1)/δ_K neighbours outside each clique in W containing v (`limsup_le_of_deletion_holeDense`). The deletion hypothesis for these sets remains open.
  **Lean (P9fk).** [ReedCore.lean](../../../../ErdosSwarm/Erdos530Marginal/ReedCore.lean) proves Reed's fractional bound (Molloy–Reed) with weights: if x ≥ 0 has weight at most b on every clique and at most 2a − b on every closed neighbourhood, then x/a ∈ STAB(G) (`div_mem_stab_of_sum_le`). So G[W] is (δ, a)-clique-tight as soon as every vertex is restorable at level 2a − 1, on odd holes or not (`ApproxCliqueTight.of_cliqueRestorable`), and deleting the vertices that are not restorable at that level always suffices. For the conditional 1/√2 bound only sets W matter in which more than ε_K·m sites each have more than 2(a_K − 1)/δ_K neighbours outside every clique of W containing them (`limsup_le_of_deletion_largeExcess`). The deletion hypothesis for these sets remains open.
  **Lean (P9fl).** [LocalReedCore.lean](../../../../ErdosSwarm/Erdos530Marginal/LocalReedCore.lean) uses the local form of Reed's bound. If x ≥ 0 has weight at most b(v) on every clique containing v and at most 2a − b(v) on N[v] for each v, then x/a ∈ STAB(G) (`div_mem_stab_of_local_sum_le` in ReedCore.lean). Write ω(v) for the largest size of a clique containing v in G[W]. If every v lies in a clique Q with min(1, |Q|δ) + |N(v) ∖ Q|·δ + min(1, ω(v)δ) ≤ 2a, then G[W] is (δ, a)-clique-tight (`ApproxCliqueTight.of_reedRestorable`). Deleting all vertices failing this test suffices. For δ > 0 each such vertex has deg v > 2a/δ − ω(v) − 1 (`lt_of_mem_localExcess`). At the final leaf parameters this threshold is about K for bounded ω(v), compared to K/2 in P9fk. The conditional 1/√2 bound only needs the deletion hypothesis for hole-dense W with more than ε_K·m such sites (`limsup_le_of_deletion_localExcess`). That hypothesis remains open.
  **Lean (P9fm).** [RandomDeletion.lean](../../../../ErdosSwarm/Erdos530Marginal/RandomDeletion.lean) allows large deleted sets. If a random set X contains each vertex with probability at most η < 1 and G − X is always (δ, a)-clique-tight, then G is (δ, a/(1 − η))-clique-tight (`ApproxCliqueTight.of_random_deletion`). By a minimax argument (`exists_mixed_strategy`), for the conditional 1/√2 bound it suffices that, with η_K → 0, for every weighting 0 ≤ w ≤ 1 of the live sites with total at least ε_K·m, some set X carries at most an η_K-fraction of the weight and leaves a (δ_K, a_K)-clique-tight graph (`limsup_le_of_deletion_weighted`). X may depend on w and may have far more than ε_K·m sites. This is no stronger than the old hypothesis [paper proof]: a set of at most ε_K·m sites has weight at most ε_K·m, which is an η_K-fraction of any total of at least (ε_K/η_K)·m, and ε_K/(η_K√K) → 0 when η_K tends to 0 slowly enough. The weighted hypothesis remains open.
  **Lean (P9fn).** [LowRadius.lean](../../../../ErdosSwarm/Erdos530Marginal/LowRadius.lean) uses region growing. If 2|U| < (1 + η)^R, then for every weighting w ≥ 0 of positive total some X ⊆ U carries at most a 2η-fraction of w, and every component of G[U ∖ X] has radius at most R (`exists_lowRadius`). For the conditional 1/√2 bound, the P9fm hypothesis is therefore needed only for sets Y of live sites whose components have radius at most 3·log m/η_K, with weights on Y of total at least ε_K·m (`limsup_le_of_deletion_lowRadius`). This is no stronger than the P9fm hypothesis [paper proof]: extend w by 0 outside Y, take the X given there and use X ∩ Y; clique-tightness passes to induced subgraphs. The radius grows with m, so sets of logarithmic diameter, such as expanders, are not excluded. The hypothesis for sets of low radius remains open.
  **Lean (P9fo).** [ReducedCore.lean](../../../../ErdosSwarm/Erdos530Marginal/ReducedCore.lean) combines P9ff, P9fh and P9fn for weighted deletions. Every Y contains a set W that is clique-dense and has no tight end, such that every deletion that makes G[W] (δ, a)-clique-tight also makes G[Y] so (`exists_reduced`). No tight end means: if a clique, possibly empty, separates W into two sides, a side that is (δ, a)-clique-tight together with the clique has no vertex outside it. In particular, no component of G[W] is clique-tight. Removing vertices can increase the radius of a component, but not distances in the whole graph, so P9fn's bound survives as a bound on the weak diameter (`LowRadius.weakDiam`, `WeakDiam.subset`). For the conditional 1/√2 bound with ε_K/(η_K√K) → 0, the weighted hypothesis is therefore needed only for clique-dense sets W of live sites without tight ends in which sites of the same component are at distance at most 2⌈3·log m/η_K⌉ in the leaf (`limsup_le_of_deletion_reduced`). Up to constant factors in ε_K and η_K this is no stronger than the P9fn hypothesis [paper proof]: that one implies the P9fm hypothesis with 2ε_K and 3η_K, which passes to every W by extending w by 0, and η_K may be enlarged so that ε_K/(η_K√K) → 0. The hypothesis for these sets remains open.
  **Lean (P9fp).** [HoleReducedCore.lean](../../../../ErdosSwarm/Erdos530Marginal/HoleReducedCore.lean) adds P9fj and P9fl to P9fo, with the same constants. The reduction works for every rule that restores single vertices and passes to subsets (`exists_reduced_of_restorable`), so the core W can be taken hole-dense (`exists_holeReduced`). In a set W without tight ends, each side of a separating clique, possibly empty, that has a vertex outside the clique contains a vertex failing the local Reed condition of P9fl (`NoTightEnd.exists_mem_localExcess`). So if W has weak diameter at most D, every vertex of W is at distance at most D in the leaf from such a vertex (`NoTightEnd.exists_dist_le_localExcess`). For the conditional 1/√2 bound, the hypothesis of P9fo is needed only for hole-dense W, and only for weightings that put more than an η_K-fraction of the weight on the vertices failing the condition; otherwise those vertices are deleted (`limsup_le_of_deletion_holeReduced`). This is a special case of the P9fo hypothesis, hence no stronger. It remains open.
  **Lean (P9fq).** [SparseCore.lean](../../../../ErdosSwarm/Erdos530Marginal/SparseCore.lean) handles sites whose neighbours are almost all pairwise non-adjacent. Let T ⊆ N(v) be independent, E = N(v) ∖ T and s ≥ 1. A uniformly random independent set S satisfies (2^s + 1)·P(v ∈ S) + (2/s)·E|S ∩ T| + E|S ∩ E| ≥ 1 (`card_indep_le`). A greedy covering step (`exists_smul_stab_of_cover`) then gives x/a ∈ STAB(G) whenever x ≥ 0 and (2^s + 1)·x(v) + (2/s)·x(T) + x(E) ≤ a at every v, where T and s may depend on v (`div_mem_stab_of_sparse_sum_le`). So G[W] is (δ, a)-clique-tight if every v has such T and s with (2^s + 1 + 2|T|/s + |E|)·δ ≤ a (`ApproxCliqueTight.of_sparseRestorable`). At the final leaf parameters an independent neighbourhood may have (1/4 − o(1))·K·log₂ K sites [paper proof: s = ⌊log₂ K − log₂ log₂ K⌋], compared to about K in P9fl. For the conditional 1/√2 bound, the P9fm hypothesis is needed only for weightings that put more than an η_K-fraction of the weight on the sites failing P9fl's condition, and more than an η_K-fraction on the sites failing this one (`limsup_le_of_deletion_sparse`). It remains open.
  **Lean (P9fs).** [OccupancyCore.lean](../../../../ErdosSwarm/Erdos530Marginal/OccupancyCore.lean) weakens P9fq's condition on the neighbours. For a uniformly random independent set, the count at a site v needs only α, β ≥ 0 with i(F) + 1 ≤ α + β ∑ |U| for every F ⊆ T, where T ⊆ N(v) and U runs over the i(F) independent subsets of F (`LocalOccupancy`, `card_indep_le_of_occupancy`). If every F ⊆ T contains an independent set of size at least |F|/q, e.g. if T is q-colourable (`exists_indep_of_coloring`), then α = 2^{4rt} + 1 and β = 2/t work for 8q ≤ 2^r and t ≥ 1 (`localOccupancy_of_hall`). So x/a ∈ STAB(G) if x ≥ 0 and α x(v) + β x(T) + x(N(v) ∖ T) ≤ a at every v (`div_mem_stab_of_occupancy_sum_le`, `ApproxCliqueTight.of_occupancyRestorable`). On paper: with b = 1/K and r = o(log K) this allows (1 − o(1)) K log₂ K/(16r) such neighbours. For the conditional 1/√2 bound, the P9fm hypothesis is needed only for weightings with more than an η_K-fraction on the sites failing P9fl's condition and more than an η_K-fraction on those failing the new one (`limsup_le_of_deletion_occupancy`); the latter also fail P9fq's (`occupancyExcess_subset`). Mixing with Reed sites as in P9fr is not included. The hypothesis remains open.
  **Lean (P9fv).** [CliqueOccupancy.lean](../../../../ErdosSwarm/Erdos530Marginal/CliqueOccupancy.lean) shows that P9fs's occupancy condition can fail only near large cliques or at high degree. If the cliques in F have at most r elements and its independent sets at most a, then |F| ≤ (2a)^r (`card_le_of_clique_le`). So the independent subsets of F with fewer than t elements are at most half of all, once there are enough of them (Shearer's argument), and for all r and t ≥ 1 one α gives `LocalOccupancy G T α (2/t)` for every T whose cliques have at most r elements (`exists_localOccupancy_of_clique_le`). Hence, for fixed r and C, a_K → 1 and every large K, each site failing P9fs's condition for (b(2 − b), a_K), b = 1/K, has more than C·K neighbours or a clique of more than r neighbours (`eventually_occupancyExcess_subset_cliqueSites`). For the conditional 1/√2 bound, the P9fm hypothesis is needed only for weightings with more than an η_K-fraction on these sites and more than an η_K-fraction on those failing P9fl's condition, for any fixed r and C (`limsup_le_of_deletion_clique`). Here r and C do not grow with K, and α is not explicit. The hypothesis remains open.
- **(b) High degree needs many witnesses [paper proof].** A recorded pair f₁ < f₂ can witness only the edges from v to f₁ + f₂ − v and to v ± (f₂ − f₁), so at most 3 edges at v. A vertex of degree D with h heavy edges therefore uses at least (D − h)/3 distinct recorded pairs. In (a) this means at least (⌊K/2⌋ − h)/3 of them at each vertex.
  **Lean (P9fd).** [`degree_le_card_heavy_add_three_mul`](../../../../ErdosSwarm/Erdos530Marginal/WitnessCount.lean) proves deg v ≤ |H| + 3|P| when each neighbour of v belongs to the heavy set H or has a witness in P.
- **(c) Large overlaps need them too [paper proof].** Let W = Q ∩ Q′ and u ∈ Q ∖ Q′. All |W| edges from u to W are present, so if h of them are heavy, u uses at least (|W| − h)/3 distinct recorded pairs for W alone. The same holds for every u′ ∈ Q′ ∖ Q. Breaking condition 2 thus needs more than κ(r, η)K/6 witnesses at each such vertex, heavy edges included.
  **Lean (P9fe).** [`OverlapWitness.lean`](../../../../ErdosSwarm/Erdos530Marginal/OverlapWitness.lean) proves |Q ∩ Q′| ≤ |Q ∩ Q′ ∩ H| + 3|P| for a clique Q and u ∈ Q ∖ Q′ when each edge from u into Q ∩ Q′ is heavy (other end in H) or witnessed by a pair in P (`card_inter_le_card_heavy_add_three_mul`). Under this edge condition at every vertex, distinct maximal cliques have such a vertex on each side (`exists_card_inter_le_of_isMaximalClique`).
- **(d) A small pool of record pairs is harmless [cited: [DENSITY.md](DENSITY.md), "The fixed-pool bound"].** If all edges are witnessed by o(m^{5/16}) recorded pairs, deleting o(m) vertices leaves a disjoint union of cliques, so r = 1. An obstruction needs heavy pairs, or a number of recorded pairs that is not o(m^{5/16}).
  **Lean (P9fh).** [MinimalCore.lean](../../../../ErdosSwarm/Erdos530Marginal/MinimalCore.lean) describes what must be deleted in any leaf. Call M a minimal obstruction if G[M] is not (δ, a)-clique-tight but G[Z] is for every proper subset Z of M. Such an M has no separating clique, so it is connected (`MinObstruction.eq_or_eq_of_clique_cover`), and by P9ff each vertex v of M has more than (a − 1)/δ neighbours in M outside each clique of M containing v (`MinObstruction.cliqueDense`). Deleting a maximal disjoint family of them leaves a clique-tight graph (`exists_disjoint_minObstructions`). For the conditional 1/√2 bound only leaves matter in which disjoint minimal obstructions have more than ε_K·m vertices in total (`limsup_le_of_deletion_minObstruction`). The deletion hypothesis for those leaves remains open.
  **Lean (P9fi).** [TwinCore.lean](../../../../ErdosSwarm/Erdos530Marginal/TwinCore.lean) replaces minimal obstructions by sets described by adjacency alone. Replacing vertices by independent sets keeps (δ, a)-clique-tightness (`ApproxCliqueTight.comap`), so a vertex with the same neighbours as another one can always be restored, and distinct vertices of a minimal obstruction have different neighbourhoods in it (`MinObstruction.not_twins`). Call M an irreducible core if it is clique-dense, has no separating clique and has no two vertices with the same neighbourhood in M. For the conditional 1/√2 bound only leaves matter in which disjoint irreducible cores have more than ε_K·m vertices in total (`limsup_le_of_deletion_irreducibleCore`). The deletion hypothesis for those leaves remains open.
- **(e) Local structure alone excludes nothing [cited: DENSITY.md, "Packing S1 or any fixed connected graph"].** For a fixed connected graph such as C₅[K_t], record pairs alone give Θ(m^{3/4}) disjoint copies in a terminal graph. That is o(m), so deletion removes them. Failure of Question C needs a positive fraction of m.

So the question about origins is this. **[open] Can heavy pairs, or at least about m^{5/16} different recorded pairs, produce more than ε_K·m vertices that are in none of the covered situations?** Such vertices would be of one of two kinds:
- *many cliques:* the neighbours of v outside any r cliques number more than λ(r, η)/δ_K, of order K;
- *large overlap:* v lies in two cliques sharing more than κ(r, η)/δ_K vertices, also of order K, that cannot be merged or dropped within condition 3.

(b) and (c) bound the number of record witnesses from below. They give no bound on how many vertices can have that many, and nothing here limits heavy pairs.

## 5. Reproduce

```
cd experiments/erdos530/upper-marginal-sharp/terminal
python3 -IB clique_cover_check.py | diff - clique_cover_check.log
```

Standard library only, about 2 s. Parts A–C use exact integers and Fractions. Part D is a seeded floating-point simulation.
