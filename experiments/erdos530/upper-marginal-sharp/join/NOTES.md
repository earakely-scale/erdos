# (C_max) under complete joins G₁ ∨ G₂: reduction, partial results, exact checks

Task t-9746dea30f. Notation as in [../NOTES.md](../NOTES.md) §0 and §5: retention π, c_v = π_v/(2−π_v), ρ_v = π_v(2−π_v), p_v = P(v ∈ f(X)), y_v = p_v²/c_v = ρ_vγ_v², and Ψ(a) = max_{x∈STAB(G)} Σ_v a_v√(c_v x_v).
"The clique value for f" means y ∈ STAB(G). (C) is the every-rule version, (C_max) the maximum-rule version (../NOTES.md §9).
G₁ ∨ G₂ is the complete join: vertex set V₁ ⊔ V₂, the edges of both sides, and every pair (u ∈ V₁, v ∈ V₂) as an edge.

**Outcome: partial results.** The general question (does (C) or (C_max) pass from G₁ and G₂ to G₁ ∨ G₂?) stays **open**. No counterexample was found.
- [proved] The reduction (Theorem J: STAB, facets, Ψ and a gauge criterion of the join), the join rule (Lemma R), the decoupled case (Lemma D), and a reduction of every facet with a clique on one side to G₁ ∨ K_m (Proposition K).
- [proved] Proposition K reduces G₁ ∨ G₂ with G₂ perfect to the iterated cones G₁ ∨ K_m, and G ∨ K̄_m to the cone G ∨ K₁ (Corollary K1). For G = C₅ and K̄_m this re-derives a case already covered by antihole Corollary 4 type (iv).
- **[exact computation] Theorem J5: every rule on C₅ ∨ K₂ has the clique value at every π ∈ [0,1]⁷** (§5a). The antihole enumerator finds 34 360 generic maximum-weight rules (1 718 up to symmetry), and every one passes the exact Bernstein check of x(C₅) + 2x(K₂) ≤ 2 on the whole box. This facet is of none of the antihole Corollary 4 types (i)–(vi).
- **[proved from J5 and antihole Theorem W] Corollary J5′: every rule on C₅ ∨ B, for every bipartite graph B, has the clique value at every π.** This is a new infinite class (§5a). By Lemma S it adds the inequality type (vii) below to antihole Corollary 4.
- **[exact computation] Theorem W₇ (t-35e82982e6): every rule on the 7-wheel W₇ = C₇ ∨ K₁ has the clique value at every π ∈ [0,1]⁸** (§5b). All 522 200 generic maximum-weight rules (37 300 up to symmetry) pass the exact Bernstein check of the wheel facet x(C₇) + 3x_h ≤ 3 on the whole box. With Corollary K1 this gives **every rule on C₇ ∨ K̄_m, for every m** [proved from W₇ and K1], a new infinite class.
- **[exact computation] Theorem J5K3 (t-7ea1858bb7): every rule on C₅ ∨ K₃ has the clique value at every π ∈ [0,1]⁸** (§5c). All 571 800 generic maximum-weight rules (9 530 up to the 60 symmetries) pass the exact Bernstein check of x(C₅) + 2x(K₃) ≤ 2 on the whole box.
- **[proved from J5K3, J5 and antihole Theorem W] Corollary J5″: every rule on C₅ ∨ P, for every perfect graph P with ω(P) ≤ 3, has the clique value at every π** (§5c). This contains Corollary J5′.
- **[exact computation] Theorem J5K4 (t-77f29dda1e): every rule on C₅ ∨ K₄ has the clique value at every π ∈ [0,1]⁹** (§5f). A search cut to a fundamental domain of the 240 symmetries (Claim D [proved]) lists all 40 538 classes (9 729 120 generic maximum-weight rules), and every class passes the exact Bernstein check of x(C₅) + 2x(K₄) ≤ 2 on the whole box. The cut reproduces the committed C₅ ∨ K₂ and C₅ ∨ K₃ class lists byte for byte.
- **[proved from J5K4, J5K3, J5 and antihole Theorem W] Corollary J5‴: every rule on C₅ ∨ P, for every perfect graph P with ω(P) ≤ 4, has the clique value at every π** (§5f). This contains Corollary J5″.
- **[exact computation] Theorem A₇′ (t-5a2679931d): every rule on the antihole cone C̄₇ ∨ K₁ has the clique value at every π ∈ [0,1]⁸** (§5d). All 2 281 356 generic maximum-weight rules (162 954 up to symmetry) pass the exact Bernstein check of the join facet x(C̄₇) + 2x_h ≤ 2 on the whole box. With Corollary K1 this gives **every rule on C̄₇ ∨ K̄_m, for every m** [proved from A₇′ and K1], a new infinite class.
- [proved] Two limits on proof methods: the cone lemma is tight on K₂ (Proposition C for every rule, and C′ for maximum rules, which agree there), and the side values E α_a(G_i) alone cannot give the join (Example N).
- [proved; `p3` checks it] The maximum rule (cardinality first) and the maximum-weight rule already differ on the cone P₃ (§2), so the dominant-hub calculation and Proposition C are every-rule statements. The maximum-rule cone has its own form (Proposition C′).
- [computation] Exact facet lists for W₅, W₇, C̄₇ ∨ K₁, C₅ ∨ K₂, C₅ ∨ C₅. Exact marginals of the generic maximum rule and of the generic maximum-weight rule give no violation of any join facet: 1000 random generic a per π, 7 rational π per graph (four homogeneous including 99/100, two random, one random near 1).
- [numerical] A float hill-climb over (a, π) on the same five joins, with the best point rechecked exactly, also finds no violation (§6).
- The #530 constant is unchanged. The "Proved bounds" table of ../../ROADMAP.md is unchanged.

Labels: **[proved]** a paper proof is in this file (or cited by lemma number); **[cited: file §]**; **[computation]** exact rational arithmetic, logs in `logs/`; **[numerical]** floating point, evidence only.

Script: [join_check.py](join_check.py) (standard library only, Fractions/integers for every decision, argparse, refuses to run under `python -O`). It imports the stdlib module [../antihole/graphs.py](../antihole/graphs.py) for C₅, C₇, C̄₇ and W₆ (= W₅ here). Rerun: see §7.

## 1. Stable sets and facets of a join [proved]

**Lemma 0.** The stable sets of G₁ ∨ G₂ are exactly the stable sets of G₁ and the stable sets of G₂ (two vertices on different sides are adjacent).

**Theorem J.** Let STAB_i = STAB(G_i), and for z ≥ 0 on V_i let g_i(z) = min{t ≥ 0 : z ∈ t·STAB_i} be the gauge of STAB_i.
- (a) STAB(G₁ ∨ G₂) = conv(STAB₁ × {0} ∪ {0} × STAB₂) = {(t y₁, (1−t) y₂) : y_i ∈ STAB_i, t ∈ [0,1]}.
- (b) For y ≥ 0: y ∈ STAB(G₁ ∨ G₂) ⟺ g₁(y₁) + g₂(y₂) ≤ 1. Here g_i(z) = max f·z/r over the nontrivial facets f·x ≤ r (r > 0) of STAB_i.
- (c) The facets of STAB(G₁ ∨ G₂) are x_v ≥ 0 and, for every pair of nontrivial facets f_i·x ≤ r_i of STAB_i, the normalized sum f₁·x₁/r₁ + f₂·x₂/r₂ ≤ 1.
- (d) Ψ_join(a) = √(Ψ₁(a|V₁)² + Ψ₂(a|V₂)²).

*Proof.*
- (a) By Lemma 0 every vertex of STAB(G₁ ∨ G₂) lies in STAB₁ × 0 or 0 × STAB₂, and both sets lie in STAB(G₁ ∨ G₂). Both contain the origin, so a convex combination λ(y₁, 0) + (1−λ)(0, y₂) is (λy₁, (1−λ)y₂).
- (b) STAB_i is down-closed and full-dimensional. So for z ≥ 0 and t > 0, z ∈ t·STAB_i iff f·z ≤ t·r for every nontrivial facet. Every vertex lies in a maximal clique Q, whose facet x(Q) ≤ 1 gives g_i(z) ≥ max_v z_v. So g_i(z) = 0 only at z = 0 = 0·STAB_i, and the formula for g_i holds. By (a), y ∈ STAB iff some t ∈ [0,1] has g₁(y₁) ≤ t and g₂(y₂) ≤ 1 − t, that is iff g₁(y₁) + g₂(y₂) ≤ 1.
- (c) By (b), STAB(G₁ ∨ G₂) = {y ≥ 0 : f₁·y₁/r₁ + f₂·y₂/r₂ ≤ 1 for all pairs}, since the largest pair sum is g₁ + g₂. Each pair inequality is a facet. Take n₁ affinely independent stable sets of G₁ tight on f₁, as points (x₁ⁱ, 0), and n₂ of G₂ tight on f₂, as points (0, x₂ʲ). They are tight on the pair. Suppose Σλ_i(x₁ⁱ, 0) + Σμ_j(0, x₂ʲ) = 0 with Σλ + Σμ = 0. Applying f₁ to the first block gives r₁Σλ_i = 0, and likewise Σμ_j = 0. Affine independence on each side then forces λ = μ = 0. So the n₁ + n₂ points are affinely independent.
- (d) Σ_{V₁} a_v√(c_v t y₁ᵥ) + Σ_{V₂} a_v√(c_v(1−t)y₂ᵥ) has maximum √t Ψ₁ + √(1−t) Ψ₂ over y_i ∈ STAB_i. By Cauchy–Schwarz, the maximum over t is √(Ψ₁² + Ψ₂²), at t = Ψ₁²/(Ψ₁² + Ψ₂²). ∎

So (C) or (C_max) on G₁ ∨ G₂ at π says: g₁(y₁) + g₂(y₂) ≤ 1 for every rule (or every maximum rule). The side hypotheses give only g₁(y₁) ≤ 1 and g₂(y₂) ≤ 1. Halving that sum is the whole content.
- For (C): by Lemma 1a of [../cmax/NOTES.md](../cmax/NOTES.md), the join rule restricted to V_i is a randomized rule on G_i with the same γ_v, so (C) on G_i gives g_i(y_i) ≤ 1.
- For (C_max) the restriction is **not** a maximum rule on G_i: when side i loses, it returns ∅ although X_i may contain a vertex. Complete it first. When side i wins, the join's set is a stable set of G_i[X_i] of size α(join[X]) ≥ α(G_i[X_i]), so it is a maximum stable set of G_i[X_i]. When side i loses, return a fixed maximum stable set of G_i[X_i] instead of ∅ (for the generic rule, f_i(X_i)). The completed rule is a maximum rule on G_i whose randomness (X_{3−i} and the join rule's own) is independent of X_i. Its marginals p̃ dominate the restricted ones, p ≤ p̃ coordinatewise (for the generic rule, Lemma R gives p_v = E[1{v ∈ f_i(X_i)} φ_i] ≤ P(v ∈ f_i(X_i)) = p̃_v). (C_max) on G_i, applied to each deterministic rule in the mixture, gives p̃²/c ∈ STAB_i by Jensen (p̃_v² ≤ E_r (p̃_v^{(r)})²) and convexity. STAB_i is down-closed, so y_i ≤ p̃²/c gives g_i(y_i) ≤ 1.

[computation] `facets JOIN` checks Lemma 0 and (c) exactly. Each side list is complete by vertex enumeration (all n-subsets of the rows solved in Fractions). Every pair inequality is valid on all stable sets of the join, and has n affinely independent tight stable sets. On W₅, C₅ ∨ K₂, W₇ and C̄₇ ∨ K₁, the join list with x ≥ 0 has exactly the stable sets as vertices (924, 1716, 12 870, 12 870 systems). On C₅ ∨ C₅ (C(46,10) ≈ 4·10⁹ systems) completeness is not enumerated; it is Theorem J(c). W₅ agrees with [../antihole](../antihole/NOTES.md). The adjacency equals graphs.py `W6`. The join facets are its rows, minus the rim rank x(rim) ≤ 2, which x(rim) + 2x(hub) ≤ 2 and x(hub) ≥ 0 imply. Logs: `logs/facets_*.log`.

## 2. The rule on a join [proved]

**Lemma R.** Let a be generic, X = X₁ ⊔ X₂, and f_i the generic rule on G_i.
- α(join[X]) = max(α(G₁[X₁]), α(G₂[X₂])). The maximum-cardinality stable sets of join[X] are those of the side(s) attaining it.
- So the generic maximum rule picks f₁(X₁) if key₁(X₁) > key₂(X₂), and f₂(X₂) otherwise, with key_i = (α(G_i[X_i]), a(f_i(X_i))) in lexicographic order.
- The generic maximum-weight rule (every-rule version, via Lemma 1e of [../antihole/NOTES.md](../antihole/NOTES.md)) does the same with key_i = α_a(G_i[X_i]).
- The two rules differ already on a cone, since a hub of large weight loses every cardinality comparison against two side vertices (Example P₃ below).
- Hence, for v ∈ V₁, **p_v = E[1{v ∈ f₁(X₁)} · φ₁(X₁)]** with φ₁(X₁) = P_{X₂}(key₂(X₂) < key₁(X₁)), and symmetrically on V₂. X₁ and X₂ are independent.

*Proof.* Lemma 0. ∎ [computation] `rules` checks Lemma R against a definition-level brute force over all stable subsets of every X on the join graph itself (20 samples per (π, rule type), so 280 per graph).

**Lemma D (decoupled case).** Suppose φ₁ ≡ s on {X₁ : f₁(X₁) ≠ ∅} and φ₂ ≡ 1 − s on {X₂ : f₂(X₂) ≠ ∅}. Suppose also that the side rules have the clique value at π. Then the join rule has it.
*Proof.* Then p = (s p̃₁, (1−s) p̃₂) with p̃_i the side marginals, so y = (s² ỹ₁, (1−s)² ỹ₂). g_i is positively homogeneous, so g₁(y₁) + g₂(y₂) ≤ s² + (1−s)² ≤ 1. ∎
Example (**every-rule case**: the maximum-weight rule; the same computation, though not Lemma D's hypothesis as stated): a dominant hub (cone G ∨ K₁, hub weight above α_a(G)) has φ_G ≡ 1 − π_h and φ_h ≡ 1. So g_G(y_G) + y_h = (1−π_h)² g_G(ỹ_G) + ρ_h ≤ (1−π_h)² + ρ_h = 1.
This does **not** apply to the maximum rule (C_max), which compares cardinalities first: there the hub wins only when α(G[X]) ≤ 1.

**Example P₃ (the rules differ) [proved; `p3` checks it by Lemma R and by brute force].** P₃ = K̄₂ ∨ K₁ with leaf weights 1 and 2 and hub weight 4, so the hub is dominant (4 > 3 = α_a(K̄₂)).
- At π ≡ 1/2 the maximum rule (cardinality first) takes both leaves whenever both are present. Its marginals are (3/8, 3/8, 3/8).
- The maximum-weight rule takes the hub whenever it is present. Its marginals are (1/4, 1/4, 1/2), as the dominant-hub calculation gives.
- With hub retention 1 (leaves at 1/2), the expected weights are 15/4 for the maximum rule and 4 for the maximum-weight rule.
In general φ₁ increases with key₁: the side wins when its own set is large. This correlation is what a proof must control (Proposition C and Example N show it can't be dropped).

## 3. Facets with a clique on one side reduce to G₁ ∨ K_m [proved]

**Proposition K.** Let f₂ = 1_Q be a clique facet x(Q) ≤ 1 of G₂, and f₁·x ≤ r₁ any nontrivial facet of G₁.
- The join facet f₁·x₁/r₁ + x(Q) ≤ 1 has support in V₁ ∪ Q, and join[V₁ ∪ Q] = G₁ ∨ K_{|Q|}.
- By Lemma 1a of [../cmax/NOTES.md](../cmax/NOTES.md), every rule on G₁ ∨ G₂ restricts to a randomized rule on G₁ ∨ K_{|Q|} with the same γ_v. So this facet holds for every rule on G₁ ∨ G₂ at π if it holds for every rule on G₁ ∨ K_{|Q|} at π|.
- If f₁ is also a clique facet 1_P, the join facet is x(P ∪ Q) ≤ 1 with P ∪ Q a clique of the join. That holds for every rule at every π ([cited: ../NOTES.md §5; ../greedy/NOTES.md "Corollary for any rule"]).

Consequences:
- Two perfect sides: every join facet is a clique facet (the classical fact that joins of perfect graphs are perfect).
- **G₂ perfect:** (C) on G₁ ∨ G₂ at every π follows from (C) on G₁ ∨ K_m at every π, for every m ≤ ω(G₂). Since G₁ ∨ K_m = (G₁ ∨ K_{m−1}) ∨ K₁, a *cone lemma* ("(C) on G at every π ⟹ (C) on G ∨ K₁ at every π", for all G) would give the join lemma whenever one side is perfect.
  The remaining join facets, with non-clique facets on both sides (e.g. the rank facets of C₅ ∨ C₅), need the join itself.
- (C) is used here, not (C_max): Lemma 1a turns a maximum rule into a randomized rule on the induced subgraph, which need not be maximum. Since (C) implies (C_max), the conclusions hold for (C_max) too.

**Corollary K1 [proved].** If every rule on G ∨ K₁ has the clique value at every π, then so does every rule on G ∨ K̄_m (m ≥ 1 pairwise non-adjacent vertices, each joined to all of G).
*Proof.* The nontrivial facets of K̄_m are x_v ≤ 1. So every join facet is (G facet)/r ⊕ e_v, supported on G ∨ {v} ≅ G ∨ K₁. Apply Proposition K with Q = {v}. ∎
- For G = C₅ (from W₅, [cited: ../antihole/NOTES.md Theorem W]) this gives C₅ ∨ K̄_m. That case is **not new**: its facets are cliques and x(C₅) + 2x_h ≤ 2, which are types (v) and (iv) of antihole Corollary 4.
- The join facets of W₇ = C₇ ∨ K₁ (x(C₇) + 3x_h ≤ 3), of C̄₇ ∨ K₁ (x(C̄₇) + 2x_h ≤ 2) and of C₅ ∨ K₂ (x(C₅) + 2x(K₂) ≤ 2) are of none of the types (i)–(vi). So an exact certificate for W₇ or C̄₇ ∨ K₁ would, with K1, give the new classes C₇ ∨ K̄_m and C̄₇ ∨ K̄_m.

**Why a clique cannot be merged into one hub.** A rule on G ∨ K_m compresses to a rule on the cone G ∨ K₁ with π_h = 1 − Π(1−π_u) and p_h = p(Q). The heaviest present clique vertex plays the hub, so this is a mixture over which one is present. But Σ_{u∈Q} p_u²/c_u can exceed p(Q)²/c_h: with only u₁ ever winning, it is ρ_{u₁}θ² against π_{u₁}²θ²(2−π_h)/π_h < ρ_{u₁}θ² when π_h > π_{u₁}. So G ∨ K_m does not follow from the single-hub cone by merging. It needs the iterated cone above.

## 4. The cone: an exact reformulation and its tightness [proved]

**Proposition C.** On the cone G ∨ K₁ (hub h, weight t, retention π_h), let W = α_a(G_π). By Theorem J(d) and the dual form ../NOTES.md §5, (C) at (π, π_h) is equivalent to: for all a ≥ 0 and t ≥ 0,

  (1 − π_h)·E W + π_h·E max(W, t) ≤ √(Ψ_G(a)² + c_h t²).

*Proof.* α_a(cone[X]) = max(t·1{h ∈ X}, W) by Lemma 0, and h is independent of X ∩ V(G). ∎
- At π_h = 1 it reads E max(W, t) ≤ √(Ψ_G(a)² + t²) for all t ≥ 0. This is a statement about G alone.
- Proposition C is the **every-rule** case (C). It is not the maximum-rule case: the maximum rule keeps a G-set of two or more vertices even when the hub is heavier (Example P₃).
**Proposition C′ (the maximum-rule cone) [proved].** Write m = α(G[X]) and M = α_a^max(G[X]), the largest a-weight of a maximum-cardinality stable set of G[X] (M = 0 if X ∩ V(G) = ∅). Then (C_max) for every maximum rule on G ∨ K₁ at (π, π_h) is equivalent to: for all a ≥ 0 and t ≥ 0,

  E M + π_h·E[1{m ≤ 1}·(t − M)₊] ≤ √(Ψ_G(a)² + c_h t²).

*Proof.* By Lemma 0 the maximum-cardinality stable sets of cone[X] are those of G[X] when m ≥ 2, those of G[X] together with {h} when m = 1 and h ∈ X, and {h} when m = 0 and h ∈ X. So the largest expected a-weight over maximum rules is E M + π_h E[1{m ≤ 1}(t − M)₊]. The dual form of ../NOTES.md §5 applied to each maximum rule, with Theorem J(d), gives the equivalence. ∎
- On G = K₁ we have m ≤ 1, so M = W and C′ coincides with C. The tightness below holds for both.

- **Tight on K₂.** Take G = K₁ (weight a, retention π) and π_h = 1. Then E max(W, t) = t + π(a − t) for t ≤ a, and (t + π(a−t))² − t² = 2tπ(a−t) + π²(a−t)². Its maximum over t is at t = a(1−π)/(2−π), where it equals πa²/(2−π) = c·a² = Ψ_G(a)². So the cone lemma has no slack at all, matching the tight clique induction of ../NOTES.md §5.

**Example N (the side values alone don't suffice) [proved; `slack` checks the numbers].**
- K₂ = K₁ ∨ K₁ at π = 1/2, a = (1, 1): U, V are independent Bernoulli(1/2). E max(U, V) = 3/4 > √((EU)² + (EV)²) = √(1/2). So no argument that uses only the numbers E α_a(G_i) ≤ Ψ_i can bound the join: it must use the slack Ψ_i − E α_a(G_i) (here √(1/3) − 1/2 per side). With Ψ, 2c = 2/3 ≥ 9/16 and K₂ is fine.
- P₃ = K₁ ∨ K̄₂: leaves weight 1 at π = 1/2, hub weight 1/2 at π_h = 1. With A = E α_a(K̄₂) = 1 and the hub gain B = (1/4)(1/2) = 1/8, the natural sufficient condition (A + B)² ≤ A² + c_h t² fails (81/64 > 5/4). The true target holds, since P₃ is perfect: (9/8)² = 81/64 ≤ Ψ² + 1/4 = 4/3 + 1/4 = 19/12 (compared exactly in Fractions; √(19/12) ≈ 1.2583).

## 5. Exact checks on the five named joins [computation]

`rules JOIN` (seed 1). Each π vector has denominator 100: homogeneous 1/10, 1/2, 9/10, 99/100 (near 1), two random vectors, and one random vector in [90, 99]/100. That makes 7 per graph. Each π gets 1000 random generic integer a, drawn from three distributions (uniform up to 10⁶, log-uniform, one side scaled). a with a tie between maximal stable sets, inside a side or across sides, is redrawn and counted.
For each a the script computes, exactly in integers over D^n:
- p of the generic maximum rule (C_max) and of the generic maximum-weight rule (every rule, Lemma 1e);
- y = p²/c in Fractions;
- g₁(y₁) + g₂(y₂).
The gauge sum equals the maximum over the explicit join facet list on 50 samples per (π, rule), which checks Theorem J(b, c). The script asserts the sum is ≤ 1.

| join | n | join facets | largest Σ (maximum rules) | largest Σ (every rule) | wall |
|---|---|---|---|---|---|
| W₅ = C₅ ∨ K₁ | 6 | 6 | 0.999805969 | 1 − 1.0e-12 | 15 s |
| C₅ ∨ K₂ | 7 | 6 | 0.999805969 | 1 − O(1e-12) | 19 s |
| W₇ = C₇ ∨ K₁ | 8 | 8 | 0.999425760 | 1 − O(1e-12) | 45 s |
| C̄₇ ∨ K₁ | 8 | 8 | 0.999802060 | 1 − O(1e-12) | 42 s |
| C₅ ∨ C₅ | 10 | 36 | 0.999802000 | 1 − O(1e-16) | 53 s |

**No violation**: every value is ≤ 1 exactly, and every log ends with rc=0 (`logs/rules_*.log`).
- The largest maximum-rule values all come at π = 99/100, where every rule's value tends to the tight w(f(V))/w₀.
- The every-rule values within 1e-12 of 1 come from near-priority weight vectors, which approach the clique case. That case has no slack (../NOTES.md §5).
- W₅ agrees with ../antihole Theorem W (every rule, every π).
- W₇, C̄₇ ∨ K₁ and C₅ ∨ K₂ have ≤ 8 vertices, so the float search over all maximum rules at homogeneous q ([cited: ../search/NOTES.md]) already covers them. C₅ ∨ C₅ (10 vertices) is outside that search.

These are samples of a, not all rules. So for C₅ ∨ C₅ the claim is only "no violation in 7000 + 7000 exact samples". C₅ ∨ K₂ is proved exactly in §5a, W₇ in §5b and C̄₇ ∨ K₁ in §5d.

## 5a. C₅ ∨ K₂ exactly, and C₅ ∨ B for bipartite B

**Theorem J5 [exact computation].** On C₅ ∨ K₂ (rim 0..4, K₂ = {5, 6}), for every π ∈ [0,1]⁷ and every generic maximum-a-weight rule, x(rim) + 2x₅ + 2x₆ ≤ 2 holds with x_v = ρ_vγ_v². Hence, by Lemma 1e of ../antihole and the clique case for the other facets (Theorem J(c): the join's nontrivial facets are this one and the five 4-cliques {i, i+1, 5, 6}), **every rule on C₅ ∨ K₂ has the clique value at every π.**
- [join_exact.py](join_exact.py) runs ../antihole/enum_fast.py and ../antihole/bern_fast.py **unchanged**. It registers C₅ ∨ K₂ as a named graph `C5K2` (adjacency from join_check.py, 20 symmetries: rim dihedral × swap of the K₂, each asserted to be an automorphism). Every other name passes through to ../antihole/graphs.py. So the method, certificates and verdict rules are those of ../antihole/NOTES.md §2 [cited]: every leaf has an exact integer witness, every pruned branch an exact Farkas certificate, and the Bernstein coefficients are exact integers. HiGHS only steers the search.
- `enum` (logs/enum_C5K2.log): 115 branching subsets, **34 360 rules, 1 718 up to symmetry** (34 360 = 20 × 1 718, so no rule is fixed by a nontrivial symmetry). There are 6 585 708 pruned branches with exact certificates. 536 s with 3 workers at load ~13. The list is logs/rules_exact_C5K2.json.
- `bern` (logs/bern_C5K2.log): **ALL VERIFIED**. 1 439 classes pass with no split; 124 need 5 boxes and 155 need 7. Self-tests cross-check every 50th rule against bern_check_g.py's construction. 50 s. The inequality is invariant under the 20 symmetries, so checking class representatives suffices.
- Negative control (logs/bern_C5K2_neg.log): with K = 19/10, every class has a corner violation, and the run ends NOT ALL VERIFIED with rc=1, as expected.

**Corollary J5′ [proved from J5, antihole Theorem W and Proposition K].** Let B be any bipartite graph. Every rule on C₅ ∨ B has the clique value at every π.
*Proof.* B is perfect, and its nontrivial facets are x(e) ≤ 1 for edges and x_v ≤ 1 for isolated vertices (its maximal cliques). By Theorem J(c), every nontrivial facet of C₅ ∨ B is one of three kinds:
- (edge of C₅) ⊕ (clique of B): a clique facet of the join;
- x(C₅)/2 + x(e) ≤ 1 for an edge e = uv of B: supported on C₅ ∪ {u, v}, which induces C₅ ∨ K₂ (Theorem J5);
- x(C₅)/2 + x_v ≤ 1 for an isolated v: supported on W₅ ([cited: ../antihole/NOTES.md Theorem W]).

Lemma 1a of ../cmax transfers each to C₅ ∨ B. ∎
- With Lemma S of ../antihole (spanning subgraphs), this adds to antihole Corollary 4's list **(vii)**: x(U ∖ e) + 2x(e) ≤ 2 for every 7-set U containing an edge e = uv such that U ∖ e induces a Hamiltonian graph on 5 vertices and u, v are adjacent to all of U ∖ e.
- The #530 constant is unchanged.

## 5b. W₇ = C₇ ∨ K₁ exactly, and C₇ ∨ K̄_m (t-35e82982e6)

**Theorem W₇ [exact computation].** On the 7-wheel W₇ (rim C₇ on 0..6, hub 7 adjacent to the whole rim; `W8` in ../antihole/graphs.py), for every π ∈ [0,1]⁸ and every generic maximum-a-weight rule, x(rim) + 3x₇ ≤ 3 holds with x_v = ρ_vγ_v². Hence **every rule on W₇ has the clique value at every π**, by this argument:
- Facets [computation, `stab_check.py W8`, logs/stab_W8.log]: STAB(W₇) is x ≥ 0, the seven triangles {i, i+1, 7}, the rim rank x(C₇) ≤ 3 and the wheel inequality x(rim) + 3x₇ ≤ 3. All 8-subsets of these 17 constraints were solved in Fractions (24 310 systems); the 30 vertices are exactly the 30 stable sets. This agrees with Theorem J(c) and with `facets W7` (logs/facets_W7.log). The rim rank is not a facet: its 7 tight stable sets all miss the hub. It follows from the wheel inequality and x₇ ≥ 0, so it needs no separate check.
- Triangles: the clique case holds for every rule at every heterogeneous π [cited: ../NOTES.md §5], and it transfers to each triangle {i, i+1, 7} by restriction [cited: ../cmax/NOTES.md Lemma 1a]. (The greedy corollary assumes a common q, so it is not cited here.)
- Wheel inequality: the Bernstein check below covers every generic maximum-a-weight rule on the whole box. Lemma 1e of ../antihole (w = (1,…,1,3), k = 3, every w_v > 0) extends it to every rule, randomized included, on (0,1]⁸, and continuity covers the boundary. This is the argument of antihole Theorem W for W₅ [cited: ../antihole/NOTES.md Theorem W].
- The run: ../antihole/enum_fast.py and ../antihole/bern_fast.py **unchanged** on the named graph `W8` (14 symmetries: the rim's dihedral group, hub fixed). Their certificates and verdict rules are those of ../antihole/NOTES.md §2 [cited]. Every leaf has an exact integer witness, every pruned branch has an exact Farkas certificate, and the Bernstein coefficients are exact integers. HiGHS only steers the search.
- `enum` (logs/enum_W8.log): 226 branching subsets, split depth 16, 2 792 resumable jobs. It ran in five resumed pieces over three turns at load ~12–20 with 2–3 workers: 3.1 worker-hours of jobs (sum of the per-job times; at most 149 s per job) and 466 s for merge_par.py with 4 processes. Each resume recomputes the frontier and asserts that it equals the saved frontier.json. The final phase (merge, the exact recheck of every leaf against all its choices, symmetry classes) is the same code run by [merge_par.py](merge_par.py) in 4 processes (logs/merge_W8.log; enum_fast.py would do it in one process). **522 200 rules, 37 300 up to symmetry** (522 200 = 14 × 37 300, so no rule is fixed by a nontrivial symmetry); 159 166 576 pruned subtrees inside the 2 792 jobs, plus 7 376 distinct prunes in the frontier phase (enum log "frontier stats": cert2 4 368 + cert3 2 774 + lp_farkas 234), so 159 173 952 pruned branches overall, each with an exact certificate. merge_par.py gives output byte-identical to enum_fast.py's on W6 (logs/merge_W6_check.log: 2 070 rules, 207 classes, equal to ../antihole/logs/rules_fast_W6.json). The class list is logs/rules_exact_W8.json.gz (gunzip -k before `bern`).
- [computation] An independent sampler, [indep_sample_W8.py](indep_sample_W8.py) (standard library, rules built from the definition with no enumerator code), drew 5 000 integer weight vectors. They gave 2 862 distinct classes, all present in the list (logs/indep_sample_W8.log, 28 s).
- `bern` (logs/bern_W8_*.log, the class list split into 4 interleaved chunks run in parallel, each with --crosscheck): **ALL VERIFIED**. 37 300 of the 37 300 classes pass with no split. Every chunk ends "ALL VERIFIED" with rc 0, and its self-tests cross-check every 50th rule against bern_check_g.py's construction and a direct exact evaluation at 2 random rational points. The inequality is invariant under the 14 symmetries, so class representatives suffice.
- Negative control (logs/bern_W8_neg.log): with K = 29/10 on every 37th class (1 000 classes, a sample), every one of the 1 000 classes has a corner violation (a genuine violation of the weakened bound), and the run ends NOT ALL VERIFIED with rc 1 (105 s). The bound 3 is attained: at π = (1, …, 1) we have X = V, and each enumerated class picks either the hub (148 classes; e.g. the generic weights (1, 2, 4, …, 128)) or a maximal rim set of size three (37 152 classes). Both give x(rim) + 3x₇ = 3 exactly. (An arbitrary, non-maximum rule can give less there, e.g. one choosing ∅.) An exact corner witness for all 1 000 negative-control classes is π = (0, …, 0, 1): only the hub is retained, every class picks it, and x(rim) + 3x₇ = 3 > 29/10.

**Corollary W₇′ [proved from Theorem W₇ and Corollary K1].** For every m ≥ 1, every rule on C₇ ∨ K̄_m (m pairwise non-adjacent hubs, each joined to the whole C₇) has the clique value at every π.
- The join facet x(C₇) + 3x_h ≤ 3 of W₇ is of none of the antihole Corollary 4 types (i)–(vi) (§3). So W₇ and the class C₇ ∨ K̄_m are new.
- The #530 constant is unchanged.

## 5c. C₅ ∨ K₃ exactly, and C₅ ∨ P for perfect P with ω(P) ≤ 3 (t-7ea1858bb7)

**Theorem J5K3 [exact computation].** On C₅ ∨ K₃ (rim 0..4, triangle T = {5, 6, 7}, every rim–triangle pair an edge), for every π ∈ [0,1]⁸ and every generic maximum-a-weight rule, x(rim) + 2(x₅ + x₆ + x₇) ≤ 2 holds with x_v = ρ_vγ_v². Hence **every rule on C₅ ∨ K₃ has the clique value at every π**, by this argument:
- Facets [computation, `join_check.py facets C5K3`, logs/facets_C5K3.log]: the join list is x ≥ 0, the five 5-cliques {i, i+1} ∪ T and x(rim) + 2x(T) ≤ 2. These are Theorem J(c)'s pairs (edge of C₅) ⊕ T and (rank of C₅) ⊕ T. Each is valid and facet-defining. All C(14, 8) = 3 003 choices of 8 tight rows, solved in Fractions, give exactly the 14 stable sets of the join as vertices. So STAB(C₅ ∨ K₃) is this list.
- 5-cliques: the clique case holds for every rule at every heterogeneous π [cited: ../NOTES.md §5]. It transfers to each 5-clique {i, i+1} ∪ T (support {i, i+1, 5, 6, 7}) by restriction [cited: ../cmax/NOTES.md Lemma 1a].
- The join facet: the Bernstein check below covers every generic maximum-a-weight rule on the whole box. Lemma 1e of ../antihole (w = (1, 1, 1, 1, 1, 2, 2, 2), k = 2, every w_v > 0) extends it to every rule, randomized included, on (0,1]⁸. Continuity covers the boundary.
- The run: [join_exact.py](join_exact.py) registers `C5K3` next to `C5K2` (60 symmetries: rim dihedral × S₃ on T, each asserted to be an automorphism). It runs ../antihole/enum_fast.py and ../antihole/bern_fast.py **unchanged** (`git diff` against the accepted head is empty for both). Their certificates and verdict rules are those of ../antihole/NOTES.md §2 [cited]: every leaf has an exact integer witness, every pruned branch has an exact Farkas certificate, and the Bernstein coefficients are exact integers. HiGHS only steers the search.
- **HiGHS guard.** At job 939, HiGHS (scipy 1.11.4, presolve on) reported the row system {d·a ≥ 1, a ≥ 1} (39 rows) infeasible. enum_fast.py then found no Farkas certificate and stopped on its assert, so no branch was pruned wrongly. The system is feasible. With presolve off, HiGHS returns a = (3, 2, 5, 10, 6, 7, 4, 9), which satisfies every row exactly (minimum d·a = 1; logs/enum_C5K3_job939.json with the 39 rows, and the exact check in logs/enum_C5K3_job939.log). Job 943 behaved the same. `join_exact.py enum` therefore installs `install_lp_guard()` before running enum_fast.py. Any non-optimal `scipy.optimize.linprog` call is retried once with presolve off, and the retry is used only if it is optimal (a *rescue*). This changes no verdict rule: LP points are still checked exactly in integers, and prunes still need exact Farkas certificates. A truly infeasible system stays infeasible, so a rescue can only turn an abort into an exactly checked step. The 2 040 jobs ran in four groups:
  - 946 jobs (0–948 except 939, 943 and 944) ran without the guard. Ten of them, drawn with `random.Random(7)`, were rerun under the guard ([enum_jobs.py](enum_jobs.py)), and their leaves and statistics are identical (logs/enum_C5K3_guardcheck.log). enum_jobs.py keeps running the other jobs when one fails and then exits 1, listing the failed ids (logs/enum_jobs_exit.log: job 939 without the guard fails with no job file and exit 1, with the guard it runs and exits 0).
  - Job 939 ran under the guard on its own: 8 retries, 1 rescue (= its 7 LP Farkas prunes + 1).
  - 193 jobs (943, 944 and 949–1139) ran under a first version of the same guard that did not count rescues. They were rerun from scratch under the counting guard: 2 rescues, 3 493 retries, and leaves and statistics identical to the original job files for 193 of 193 jobs ([cmp_jobs.py](cmp_jobs.py), logs/enum_C5K3_guard193.log).
  - The other 900 jobs ran under the counting guard: 0 rescues (a rescue is printed in logs/enum_C5K3.log when it happens; `grep -c "rescue ("` gives 0).
- `enum` (logs/enum_C5K3.log): 242 branching subsets, split depth 16, 2 040 resumable jobs. Each resume recomputes the frontier and asserts that it equals the saved frontier.json. 4.88 worker-hours of jobs (17 578 s, the sum of the per-job times; at most 89 s per job) at load ~12–17 with 4 workers. The last enum piece wrote the last of the 2 040 job files at 18:59:44 UTC, and its timeout then stopped enum_fast.py's single-threaded final phase (so logs/enum_C5K3.log ends with rc=124). The final phase ran instead in merge_par.py (`join_exact.py merge C5K3`, logs/merge_C5K3.log): it found all 2 040 job files (it exits if one is missing), asserted each job id and prefix against frontier.json, rechecked every leaf, and ended with rc 0 (the handoff is recorded at the end of logs/enum_C5K3.log). On C5K2 merge_par.py reproduces logs/rules_exact_C5K2.json byte for byte (logs/merge_C5K2_check.log). **571 800 rules, 9 530 up to symmetry** (571 800 = 60 × 9 530, so no rule is fixed by a nontrivial symmetry). merge_par.py took 1 032 s with 4 processes at load ~14. There are 303 870 004 pruned subtrees inside the 2 040 jobs (subtree stats summed over the job files: cert2 302 840 071 + cert3 959 142 + lp_farkas 70 791) plus 4 178 prunes in the frontier phase (cert3 3 852 + lp_farkas 326), so 303 874 182 pruned branches overall, each with an exact certificate. The class list is logs/rules_exact_C5K3.json.gz (gunzip -k before `bern`).
- [computation] Independent sampler: `indep_sample_W8.py --graph C5K3` (standard library, rules built from the definition, no enumerator code) drew 5 000 integer weight vectors (seed 530, 0 redraws for ties). They gave 2 522 distinct classes, all in the list of 9 530 (logs/indep_sample_C5K3.log, PASS, 57 s).
- `bern` (logs/bern_C5K3_*.log, the class list in 4 interleaved chunks rules[i::4], each with --crosscheck): **ALL VERIFIED**. Every chunk ends "ALL VERIFIED" with rc 0 (412–427 s each, run in parallel at load ~14), and its self-tests cross-check every 50th rule against bern_check_g.py. 7 995 of the 9 530 classes pass with no split. 649 need 5 boxes and 886 need 7 boxes (maximum depth 2). All 571 800 rules therefore satisfy x(rim) + 2x(T) ≤ 2 on [0,1]⁸.
- Negative control (logs/bern_C5K3_neg.log): with K = 19/10 on every 10th class (rules[::10], 953 classes, a sample), every one of the 953 classes fails at a box corner, and the run ends NOT ALL VERIFIED with rc 1 (58 s). The failure is genuine, since the bound 2 is attained: at the corner π = e₅ (only vertex 5 retained), ρ₅ = 1, the other ρ_v vanish, and γ₅ = [5 ∈ f({5})] = 1 for every maximal rule (bern_fast.py asserts that every listed rule is maximal), so x(rim) + 2x(T) = 2 > 19/10.
- After the join_exact.py edit, `bern C5K2 logs/rules_exact_C5K2.json --crosscheck` still says ALL VERIFIED, identical to logs/bern_C5K2.log apart from the trailer (logs/bern_C5K2_rerun.log).

**Corollary J5″ [proved from J5K3, J5, antihole Theorem W, cmax Theorem 2 and Lemma 1a].** Let P be a perfect graph with ω(P) ≤ 3. Every rule on C₅ ∨ P has the clique value at every π.
*Proof.* If P is empty (no vertices), the join is C₅ itself, covered by Theorem 2 of ../cmax [cited]. Otherwise P is perfect, so its nontrivial facets are x(Q) ≤ 1 for its maximal cliques Q, with |Q| ≤ 3. By Theorem J(c), every nontrivial facet of C₅ ∨ P is one of two kinds:
- (edge of C₅) ⊕ (maximal clique Q of P): a clique facet of the join;
- x(C₅)/2 + x(Q) ≤ 1 for a maximal clique Q of P: supported on C₅ ∪ Q, which induces C₅ ∨ K_{|Q|}. For |Q| = 1 this is W₅ ([cited: ../antihole/NOTES.md Theorem W]), for |Q| = 2 it is C₅ ∨ K₂ (Theorem J5), and for |Q| = 3 it is C₅ ∨ K₃ (Theorem J5K3).

Lemma 1a of ../cmax transfers each to C₅ ∨ P. ∎
- Corollary J5′ (bipartite B) is the case ω ≤ 2 of J5″, since every bipartite graph is perfect.
- The #530 constant is unchanged.

## 5d. C̄₇ ∨ K₁ exactly, and C̄₇ ∨ K̄_m (t-5a2679931d)

(The task text asked for "§5c"; §5c is C₅ ∨ K₃ from t-7ea1858bb7, which landed first, so this is §5d.)

**Theorem A₇′ [exact computation].** On the antihole cone C̄₇ ∨ K₁ (antihole on 0..6 with i ~ j iff |i − j| mod 7 ∉ {1, 6}, hub 7 adjacent to all of 0..6; `A7K1` in join_exact.py and join_check.py), for every π ∈ [0,1]⁸ and every generic maximum-a-weight rule, x(C̄₇) + 2x₇ ≤ 2 holds with x_v = ρ_vγ_v². Hence **every rule on C̄₇ ∨ K₁ has the clique value at every π**, by this argument:
- Facets [computation, `join_exact.py stab A7K1` = ../antihole/stab_check.py unchanged, logs/stab_A7K1.log]: STAB(C̄₇ ∨ K₁) is x ≥ 0, the seven 4-cliques {i, i+2, i+4, 7} (a maximum stable set of C₇ plus the hub), the antihole rank x(C̄₇) ≤ 2 and the join facet x(C̄₇) + 2x₇ ≤ 2. All 8-subsets of these 17 constraints were solved in Fractions (24 310 systems); the 16 vertices are exactly the 16 stable sets (∅, the 8 singletons and the 7 edges {i, i+1} of C₇, which are the non-edges of C̄₇). This agrees with Theorem J(c) and with `facets A7K1` (logs/facets_A7K1.log). The rank x(C̄₇) ≤ 2 is not a facet: its tight stable sets all miss the hub, and it follows from the join facet and x₇ ≥ 0, so it needs no separate check.
- 4-cliques: the clique case holds for every rule at every heterogeneous π [cited: ../NOTES.md §5], and it transfers to each 4-clique by restriction [cited: ../cmax/NOTES.md Lemma 1a].
- Join facet: the Bernstein check below covers every generic maximum-a-weight rule on the whole box. Lemma 1e of ../antihole (w = (1, …, 1, 2), k = 2, every w_v > 0) extends it to every rule, randomized included, on (0,1]⁸, and continuity covers the boundary. This is the argument of §5b.
- The run: [join_exact.py](join_exact.py) registers `A7K1` next to `C5K2` and `C5K3`. It asserts the adjacency above and that each of the 14 symmetries (the dihedral group of 0..6, hub fixed) is an automorphism. It runs ../antihole/enum_fast.py and ../antihole/bern_fast.py **unchanged** (`git diff` against the accepted head is empty for both). Their certificates and verdict rules are those of ../antihole/NOTES.md §2 [cited]: every leaf has an exact integer witness, every pruned branch has an exact Farkas certificate, and the Bernstein coefficients are exact integers. HiGHS only steers the search.
- `enum` (logs/enum_A7K1.log): 240 branching subsets, split depth 16, 4 848 resumable jobs. It ran in 16 resumed pieces over about 6.5 h of wall time (2026-12-15 17:48 to 2026-12-16 00:16 UTC) at load ~9–20 with 3 workers: **18.0 worker-hours of jobs** (64 934 s, the sum of the per-job times; at most 146 s per job). Each resume recomputes the frontier and asserts that it equals the saved frontier.json. The last piece wrote the last job file, and its timeout then stopped enum_fast.py's single-process final phase. The final phase ran instead in merge_par.py (`join_exact.py merge A7K1`, logs/merge_A7K1.log, 1 214 s with 4 processes at load ~10–14, rc 0). It found all 4 848 job files, asserted each job id and prefix against frontier.json and rechecked every leaf exactly. **2 281 356 rules, 162 954 up to symmetry** (2 281 356 = 14 × 162 954, so no rule is fixed by a nontrivial symmetry). There are 988 111 255 pruned subtrees inside the 4 848 jobs (cert2 982 030 694 + cert3 5 629 661 + lp_farkas 450 900) plus 3 012 prunes in the frontier phase (cert3 1 420 + lp_farkas 1 592), so 988 114 267 pruned branches overall, each with an exact certificate. The class list is logs/rules_exact_A7K1.json.gz (gunzip -k before `bern`; sha256 of the JSON b188ecab…cb6b).
- **HiGHS guard** (§5c). The first 2 114 jobs (pieces 1–8) ran before t-7ea1858bb7's `install_lp_guard()` was merged here. None of them aborted: without the guard a false "infeasible" stops enum_fast.py on its Farkas assert, so it cannot prune wrongly. The other 2 734 jobs (pieces 9–16) ran under the counting guard: 270 220 retries with presolve off and **0 rescues** (`grep -c "rescue (" logs/enum_A7K1.log` gives 0). Ten of the unguarded jobs, drawn with `random.Random(7)` from the 2 114 job files written before the guarded pieces, were rerun under the counting guard with [enum_jobs.py](enum_jobs.py) and compared with [cmp_jobs.py](cmp_jobs.py): leaves and statistics are identical for 10 of 10 jobs, with 1 126 retries and 0 rescues (logs/enum_A7K1_guardcheck.log). In those 10 jobs the retries equal the lp_farkas prunes (1 126), so every retried call was a genuinely infeasible system, which an exact Farkas certificate then pruned. 48 of the job files (a seed-530 sample of the frontier, the measure-first run in the thread, 43745) were written by a helper that calls enum_fast.py's own `run_job`, as enum_jobs.py does.
- [computation] Independent sampler: `indep_sample_W8.py --graph A7K1` (standard library, rules built from the definition, no enumerator code) drew 5 000 integer weight vectors. They gave 4 589 distinct classes (seed 530, 0 redraws for ties), all in the list of 162 954 (logs/indep_sample_A7K1.log, PASS, 38 s).
- `bern` (logs/bern_A7K1_*.log, the class list in 32 interleaved chunks rules[i::32], each with --crosscheck, 4 at a time): **ALL VERIFIED**. All 32 chunks end "ALL VERIFIED" with rc 0 (00:38–01:12 and 01:13–01:59 UTC 2026-12-16, about 8–9 min per wave of 4 at load ~10–15), and their rule counts add up to all 162 954 classes. Each chunk's self-tests cross-check every 50th rule against bern_check_g.py's construction. All 162 954 classes pass with no split (one box each). The inequality is invariant under the 14 symmetries, so class representatives suffice: all 2 281 356 rules satisfy x(C̄₇) + 2x₇ ≤ 2 on [0,1]⁸.
- Negative control (logs/bern_A7K1_neg.log): with K = 19/10 on every 300th class (rules[::300], 544 classes, a sample), every one of the 544 classes fails at a box corner, and the run ends NOT ALL VERIFIED with rc 1 (31 s). The failure is genuine, since the bound 2 is attained: at the corner π = e₇ (only the hub retained), ρ₇ = 1, the other ρ_v vanish, and γ₇ = [7 ∈ f({7})] = 1 for every maximal rule (bern_fast.py asserts that every listed rule is maximal), so x(C̄₇) + 2x₇ = 2 > 19/10.

**Corollary A₇″ [proved from Theorem A₇′ and Corollary K1].** For every m ≥ 1, every rule on C̄₇ ∨ K̄_m (m pairwise non-adjacent hubs, each joined to the whole C̄₇) has the clique value at every π.
- The join facet x(C̄₇) + 2x_h ≤ 2 is of none of the antihole Corollary 4 types (i)–(vi) (§3). So C̄₇ ∨ K₁ and the class C̄₇ ∨ K̄_m are new.
- The #530 constant is unchanged.

### 5d.1. C̄₇ ∨ K₂ facets and enumeration pilot (t-606d821b02)

**[computation]** In `A7K2`, vertices 7 and 8 are adjacent to each other and to all seven rim vertices. The only missing edges are the seven consecutive rim pairs. The graph has 17 stable sets, comprising the empty set, nine singletons and the seven missing edges. Its 28 automorphisms are the dihedral symmetries of the rim and the two permutations of the hubs. Both graph registrations agree on the adjacency and stable sets. The single-hub regression reproduced the accepted `A7K1` polytope and the same 14 symmetries in the same order. [Graph and facet checks](logs/stab_A7K2.log)

**[computation]** The facets of STAB(C̄₇ ∨ K₂) are the nine nonnegativity inequalities, the seven clique inequalities on `{i, i+2, i+4, 7, 8}` for rim indices modulo 7, and

$$
 x(\overline{C_7}) + 2(x_7+x_8) \le 2.
$$

Here $x(\overline{C_7})=\sum_{i=0}^6 x_i$. The rational vertex check solved all $\binom{18}{9}=48{,}620$ systems including the redundant rim-rank row. The join-facet check omitted that row, verified affine rank for all eight nontrivial facets, and recovered the same 17 vertices from $\binom{17}{9}=24{,}310$ systems. [Exact outputs](logs/stab_A7K2.log)

**[proved]** Each coordinate facet contains the origin and the eight unit vectors on its hyperplane. The rim-rank inequality follows from the displayed facet and nonnegativity of the hubs. A proof of the displayed inequality for every rule on this join would give the clique value for every rule on C̄₇ ∨ B for every bipartite B. Each maximal clique of a nonempty B has size 1 or 2, so Proposition K in §3 reduces the corresponding facet to §5d or to this join. For empty B the conclusion is antihole Theorem A. [Antihole Theorem A](../antihole/NOTES.md)

**[computation]** The enumerator branches on 495 subsets. At its default split depth of 18, the first 18 decisions compare pairs of adjacent vertices. Restricting all 9! strict weight rankings to those comparisons reproduced the entire list of 8,496 job prefixes in order. Each integer frontier witness satisfies its 18 comparisons strictly. [Frontier check](logs/stab_A7K2.log)

**[computation]** A uniform sample of 20 jobs without replacement (`random.Random(530)`) took 7,335.0 worker-seconds and produced 93,749 distinct labelled rules. Each integer witness was checked against every competing maximal stable set on all 495 branching subsets. Four workers ran with the LP guard and single-thread BLAS. The times below are elapsed seconds within each job, through enumeration and before writing its JSON. [Sample log and witness digests](logs/enum_A7K2_pilot.log)

| Job | Worker-s | Leaves | Job | Worker-s | Leaves |
|---:|---:|---:|---:|---:|---:|
| 352 | 1,596.5 | 17,610 | 3674 | 86.8 | 1,300 |
| 406 | 769.3 | 7,232 | 4663 | 97.5 | 1,962 |
| 550 | 140.9 | 1,097 | 4787 | 145.9 | 3,377 |
| 684 | 341.2 | 2,980 | 5387 | 62.5 | 1,345 |
| 917 | 288.1 | 2,388 | 5554 | 34.4 | 931 |
| 1490 | 749.6 | 7,175 | 5641 | 43.3 | 1,289 |
| 1731 | 109.2 | 1,073 | 6379 | 241.7 | 5,091 |
| 2167 | 979.2 | 11,960 | 6444 | 308.9 | 7,861 |
| 2771 | 780.3 | 10,646 | 8019 | 157.0 | 2,961 |
| 2806 | 329.7 | 4,162 | 8293 | 73.0 | 1,309 |

**[computation]** Mean 366.75 seconds per job, sample standard deviation 407.12. The projected enumeration cost is **865.5 ± 214.6 worker-hours**. The error is one sampling standard error, `8496 × SD × sqrt((1 − 20/8496)/20) / 3600`. The projection uses the observed load and covers enumeration. Frontier generation, JSON writes, symmetry reduction and Bernstein verification need additional time. The projection exceeds the 20-worker-hour cutoff. The every-rule inequality on C̄₇ ∨ K₂ remains open.

**[computation]** The four-worker pilot took 32m33s of wall time and 2,478.76 process CPU-seconds. Fresh runs of jobs 550, 1731 and 3674 on two workers reproduced all 3,470 leaves, integer witnesses and search statistics. Their summed worker time fell from 336.9s to 126.4s. The §7 integer check independently reproduced all 20 witness counts and digests. At the sample mean, the 472 proposed ranges of 18 consecutive job IDs average 1.83 worker-hours each. The sample file sizes project to 57.5 GiB of uncompressed job JSON across the full run. [Pilot and replay](logs/enum_A7K2_pilot.log)

**[proved]** Each labelled rule has a unique depth-18 prefix, so disjoint ranges covering job IDs 0 through 8,495 partition the labelled enumeration. A symmetry may send a rule into another range. The global symmetry-class count therefore comes from the union of the ranges' canonical representatives.

## 5e. C₅ ∨ K₄ enumeration pilot

**[computation]** The five rim vertices are numbered 0–4 and the four clique
vertices 5–8. The graph check verifies that all 240 elements of the rim
dihedral group times the clique permutation group preserve adjacency.
The exact facet check solved all 5,005 choices of nine tight constraints.
Its 15 vertices are the empty set, the nine singletons and the five nonadjacent
rim pairs. [Facet log](logs/stab_C5K4.log)

**[proved]** By Theorem J(c), each rim edge together with K₄ gives a
six-vertex clique facet. Pairing the C₅ rank facet with the K₄ clique facet
gives the only non-clique facet, $x(C_5)+2x(K_4)\le 2$. As in §5c, the
remaining every-rule test is whether the marginal vector satisfies this
inequality for every generic maximum-weight rule and every retention vector
in $[0,1]^9$. Verifying it would extend Corollary J5″ to every perfect
$P$ with $\omega(P)\le 4$ by the same clique restriction.

**[computation]** The 497 branching subsets give 6,120 jobs at the default
split depth of 18. These first 18 choices compare the weights at the two ends
of an edge. Listing the comparison outcomes over all $9!$ vertex orders
independently reproduced the entire set of job prefixes. We sampled 20 job
IDs uniformly without replacement using `random.Random(530)` and ran them
with two workers and the §5c LP guard.
The leaf counts are labelled rules. For each of the 52,510 leaves, its positive
integer weight vector selects the recorded unique winner on every branching
subset. The log gives each job's SHA-256 over its concatenated choice vectors
in DFS order. A fresh replay of jobs 458, 1837 and 3222 reproduced their 502,
32 and 2,726 leaves, including the witnesses and search statistics.
[Pilot log](logs/enum_C5K4_pilot.log)

| Job | Leaves | Worker seconds | Job | Leaves | Worker seconds |
|---:|---:|---:|---:|---:|---:|
| 275 | 1,464 | 39.0 | 4009 | 1,008 | 28.1 |
| 458 | 502 | 14.7 | 4146 | 5,752 | 160.2 |
| 745 | 505 | 13.2 | 4520 | 1,629 | 45.8 |
| 865 | 790 | 20.6 | 4565 | 11,728 | 335.1 |
| 1403 | 7,835 | 216.3 | 4570 | 11,809 | 333.8 |
| 1837 | 32 | 0.9 | 4969 | 654 | 17.0 |
| 2331 | 137 | 3.8 | 5202 | 280 | 7.3 |
| 2693 | 1,177 | 30.5 | 5766 | 392 | 11.0 |
| 3189 | 198 | 5.5 | 6077 | 3,412 | 69.0 |
| 3222 | 2,726 | 72.4 | 6114 | 480 | 15.3 |

**[computation]** The sample took 1,439.5 worker-seconds. The projected time
for all enumeration jobs is **122.4 ± 39.8 worker-hours** (one standard error).
For $N=6120$ jobs and $n=20$ sampled times, the mean was $\bar t=71.975$ s
and the sample standard deviation was $s=104.995$ s. The estimate is
$N\bar t/3600$ with standard error $Ns\sqrt{(1-n/N)/n}/3600$.
The job timer covers sample generation, prefix replay and tree search.
Frontier construction, JSON output, the merge and Bernstein verification
have separate costs.

**[computation]** The estimate exceeds the 15-worker-hour cutoff. The
proposed split is 102 resumable job ranges $[60j,60(j+1))$, $0\le j<102$,
averaging 72 worker-minutes per range. The later merge must handle the
singleton mask 256 for vertex 8 and take the union of the ranges' canonical
rule lists. The current parallel merge uses one-byte masks. The connected-set
enumerator has a two-byte encoding. This pilot leaves the every-rule inequality
open; §5f settles it with a fundamental-domain cut (220 jobs, 2 worker-hours). [Parallel merge](merge_par.py) · [Two-byte encoding](../antihole/enum_conn.py)

**[computation]** The Bernstein regression runs with `--crosscheck` verified
all 1,718 classes on C₅ ∨ K₂ and all 9,530 on C₅ ∨ K₃. The first run
reproduced the archived output. In the second, every class had the same box
count and subdivision depth as in the four archived interleaved runs.
[Regression log](logs/bern_C5K4_registration.log)

## 5f. C₅ ∨ K₄ with a fundamental-domain cut, and C₅ ∨ P for perfect P with ω(P) ≤ 4 (t-77f29dda1e)

§5e measured the labelled C₅ ∨ K₄ enumeration at 122 ± 40 worker-h. That search finds every labelled rule, but only the classes up to the 240 symmetries matter (for C5K3, 571 800 = 60 × 9 530). The cut enumerates only the rules whose realizing cone meets a fundamental domain D of the symmetry group: 220 jobs and 1.99 worker-h instead of 6 120 jobs.

**Theorem J5K4 [exact computation].** On C₅ ∨ K₄ (rim 0..4, clique Q = {5, 6, 7, 8}, every rim–clique pair an edge), for every π ∈ [0,1]⁹ and every generic maximum-a-weight rule, x(rim) + 2x(Q) ≤ 2 holds with x_v = ρ_vγ_v². Hence **every rule on C₅ ∨ K₄ has the clique value at every π**, by the argument of §5c:
- Facets [computation, `join_exact.py stab C5K4`, logs/stab_C5K4.log, §5e]: x ≥ 0, the five 6-cliques {i, i+1} ∪ Q and the join facet x(rim) + 2x(Q) ≤ 2 (Theorem J(c)).
- 6-cliques: the clique case holds for every rule at every heterogeneous π [cited: ../NOTES.md §5], and it transfers to each 6-clique by restriction [cited: ../cmax/NOTES.md Lemma 1a].
- The join facet: the Bernstein check below covers every generic maximum-a-weight rule on the whole box. Lemma 1e of ../antihole (w = (1, 1, 1, 1, 1, 2, 2, 2, 2), k = 2, every w_v > 0) extends it to every rule, randomized included, on (0,1]⁹. Continuity covers the boundary.
- The enumeration below lists one generic maximum-weight rule from every symmetry orbit (Claim D). The inequality is invariant under the 240 symmetries, so checking the class list covers every rule.

**Domain rows.** Each is a row d with d·a ≥ 1, like every other row of the search (`domain_rows` in [join_exact.py](join_exact.py)):
- C5K2: a₀ − aᵢ (i = 1..4), a₁ − a₄, a₅ − a₆;
- C5K3: the same and a₆ − a₇;
- C5K4: the same and a₇ − a₈.

So int D = {a : rim vertex 0 is the strict rim maximum, a₁ > a₄, and the clique side is strictly decreasing}. On the rim, the dihedral group acts freely and transitively on the 10 pairs (position of the maximum, orientation). On the clique side, S_m acts freely and transitively on the m! strict orders. So a vector with distinct rim values and distinct clique values is moved into int D by exactly one of the 10·m! symmetries. `into_domain` asserts "at most one". The runs moved 59 993, 59 991 and 59 986 of the 60 000 samples and dropped only those with a tie.

**Claim D [proved].** The leaves of the cut search meet every symmetry orbit of generic maximum-a-weight rules.
*Proof.* Let f be such a rule. Its realizing set C_f = {a > 0 : a realizes every choice of f strictly} is an open polyhedral cone, nonempty since f is generic. The closed cones σ(D̄), for σ in the group, cover ℝⁿ (rotate the rim maximum to 0, orient, sort the clique side). So the finitely many closed sets σ(D̄) ∩ C_f cover the open set C_f. A finite union of closed sets with empty interiors has empty interior, so one of them has nonempty interior, and that interior lies in σ(int D) ∩ C_f. The rule σ⁻¹f is realized by σ⁻¹a whenever f is realized by a, since σ is an automorphism. So σ⁻¹f has a realizing vector in int D. The set of such vectors is open, so it contains a rational point, and scaling gives an integer a ≥ 1 with d·a ≥ 1 on every domain row and margin ≥ 1 on every choice of σ⁻¹f. Along σ⁻¹f's choices, every node's row system (path rows plus D's rows) is therefore feasible. No exact certificate (2-row, 3-row or LP-Farkas, all checked exactly) can prune it, and the DFS reaches the leaf σ⁻¹f. ∎

**Implementation.** `join_exact.py enumcut NAME OUT [enum_fast options]` runs ../antihole/enum_fast.py **unchanged** (`git diff` is empty). It loads the source as a module and wraps three of its functions before calling its `main()`:
- `samples()`: every sample is moved into D by a symmetry;
- `descend()`: the root starts with D's rows;
- `replay()`: a job's node gets D's rows first, then its prefix rows (the root DFS's row order).

Every other line is enum_fast.py's: exact leaf witnesses, exact prune certificates, job files, frontier.json and the final phase. The cut leaf set is not closed under the symmetries. merge_par.py doesn't need it to be: it takes the minimum over all symmetries of each leaf's rule, so its class list is the union of the leaves' orbits, which by Claim D is all of them. Its printed "generic max-a rules" count is the number of leaves, not of labelled rules.

**Resumable jobs.** enum_fast.py skips every job whose job file exists, and with `--split 0` the cut and the uncut search have the same one-job frontier.json. So `enum` could resume a cut jobs directory and report the cut's 3 040 C5K2 leaves as all its rules (34 360). `enum` and `enumcut` therefore write `join_mode.json` in their jobs directory: the command, the graph and, for `enumcut`, D's rows. Before any job runs, they refuse a directory whose record differs, and a directory that has files but no record. This holds whether the directory came from `--jobs` or is the default, and enumcut's default is now ../antihole/jobs/NAME-cut. logs/jobdir_mode_check.log has the refusals (enumcut then enum, enum then enumcut, another graph, no record) and a same-mode resume that reproduces the class list byte for byte. It was made with the first version of the record, whose messages were slightly shorter. The claim is exclusive, also for two runs started together (north-wren's review 48952 found both modes admitted in 13 of 200 fresh directories). Each run writes the complete record to a private temporary file in the directory and publishes it with `os.link`, which fails if `join_mode.json` exists. It never overwrites another run's record, and nobody sees half of one. Every run, winner or not, then validates the record in place, so one mode and graph per directory passes. A temporary file left by an interrupted start is neither a record nor a job file, and is ignored. The record holds the parsed graph name, so the argument order doesn't matter. [jobdir_claim_test.py](jobdir_claim_test.py) (logs/jobdir_claim_test.log, ALL PASS, rc 0) checks the following:
  - (A) two fork children call `claim_jobdir` for `enum` and `enumcut` in each of 200 fresh directories, aligned by a barrier;
  - (B) the same, with both held at a second barrier after their checks and before publishing;
  - (C) a start killed before or after publishing, followed by fresh claims;
  - (D) reordered arguments;
  - (E) the real `enum`/`enumcut C5K2 --split 0 --samples 0` commands started together in 5 directories. Each time one wins, the other exits 1 before any job, and a fresh `enum` is then refused (cut record) or reruns job 0 (enum record), never skipping it.

In A and B, every directory admitted exactly one mode, with the winner's record. The same harness on the previous claim (logs/jobdir_claim_test_b2694a3f.log) admitted both modes in 9 and 14 of 200. The §5f runs were made before this record existed, each in a fresh directory.

**9-bit merge.** merge_par.py gains a 2-byte path (automatic for n > 8, `--wide` to force it). Rules are stored as big-endian `>u2` bytes, numpy takes the symmetry minimum over all symmetries at once, and `>u2` bytes sort as the value sequences do. The default path for n ≤ 8 is unchanged. indep_sample_W8.py gains `--graph C5K4`. Its C5K3 output is unchanged (logs/indep_sample_C5K3_regression.log equals logs/indep_sample_C5K3.log line for line).

**Validation [computation]** (logs/enumcut_C5K2.log, logs/enumcut_C5K3.log, logs/merge_cut_*.log):

| join | cut jobs | cut worker-s | cut leaves | classes | full jobs | full worker-s | class list |
|---|---:|---:|---:|---:|---:|---:|---|
| C₅ ∨ K₂ | 131 | 75.5 | 3 040 | 1 718 | 1 416 | 715.9 (rerun) | sha256 457c2776… = logs/rules_exact_C5K2.json, byte-identical |
| C₅ ∨ K₃ | 172 | 776.9 | 15 370 | 9 530 | 2 040 | 17 578 | sha256 a96884b7… = gunzip of logs/rules_exact_C5K3.json.gz, byte-identical |

- Byte-identical sorted JSON lists mean equal counts and equal sets.
- C5K2 ran in enum_fast's own final phase (3 workers, 52 s wall). merge_par.py gives the same bytes on its jobs, both by default and with `--wide`.
- Full worker-s is the sum of the job files' times, as for the cut. The original full C5K2 run (§5a) recorded only its wall time, 536 s with 3 workers including the serial final phase, so its job times are unavailable. The full search was rerun on 2026-12-16 through `join_exact.py enum` with the jobs-directory record (3 workers, load ~8–12). Its 1 416 jobs took 715.9 worker-s, at most 6 s each, and 721 s of wall time in all. It reproduced logs/rules_exact_C5K2.json byte for byte, with the same 6 585 708 pruned branches and 0 LP rescues (logs/enum_C5K2_rerun.log). C5K3's 17 578 worker-s is the §5c job-time sum.
- C5K3's jobs finished with 4 workers. The 25-min timeout (rc 124, load ~20) then stopped its single-process final phase, and merge_par.py ran it instead (2 workers, rc 0). `--wide` gives the same bytes (rc 0).
- LP guard: 0 rescues in all three cut runs (`grep -c "rescue ("` gives 0).

**C₅ ∨ K₄ [computation]** (logs/enumcut_C5K4.log, logs/measure_cut_C5K4.log, logs/merge_cut_C5K4.log):
- Frontier: 220 jobs at split depth 18 (59 986 of the 60 000 samples moved into D). The 20 jobs drawn with `random.Random(530)` took 376.9 worker-s, which projects to 1.15 ± 0.21 worker-h, well under the 15 h bar. The §5e labelled projection was 122 ± 40 worker-h. [measure_jobs.py](measure_jobs.py) prints each drawn (job, seconds) pair (6.0–54.1 s), their sum, the projection and its SE (logs/measure_cut_C5K4.log). The full run's 1.99 worker-h is 4.0 SE above the projection: the job times are heavy-tailed (longest 276 s, job 55), and the sample's longest is 54 s. The run was still far under the bar.
- The full run took 220 jobs and 7 167 worker-s (1.99 worker-h, 3 workers, load ~17, longest job 276 s). It found 61 108 leaves, all with distinct rules, and 0 LP rescues. Its single-process final phase was stopped after all 220 job files were written. merge_par.py (2-byte path, 4 workers, rc 0, 4 min) gave **40 538 classes** (logs/rules_exact_C5K4.json.gz; sha256 of the JSON cc675c6e…39b9). There are 83 749 059 pruned subtrees inside the jobs (cert2 83 611 504 + cert3 130 721 + lp_farkas 6 834) plus 824 in the frontier phase (cert2 177 + cert3 639 + lp_farkas 8), each with an exact certificate.
- Orbit sizes ([orbit_sizes.py](orbit_sizes.py), logs/orbit_sizes_C5K4.log): every class has a trivial stabilizer in the 240-element group, so there are 240 × 40 538 = **9 729 120 labelled generic maximum-a rules**. The same script gives 34 360 on C5K2 and 571 800 on C5K3, the committed full totals. The §5e 20-job leaf projection, 6 120/20 × 52 510 ≈ 16.1 M, has a sampling error of about a third, and 9.73 M is ~1.2 SE below it.
- Cross-check against the uncut search ([orbit_check_C5K4.py](orbit_check_C5K4.py), logs/orbit_xcheck_C5K4.log): the §5e full jobs 458, 1837 and 3222 have 3 260 labelled leaves. For each of them, some image under the 240 symmetries has exactly the rule of a cut leaf, with rules recomputed from the integer weights on all 497 branching subsets: 3 260 of 3 260 (PASS, rc 0). Every cut leaf's recorded choice vector also equals its weights' argmax on all 497 subsets. The script exits 1 if a leaf is missing or there is nothing to check. Two single-leaf fixtures from different orbits give MISSING 1 and rc 1, and the same leaf on both sides gives PASS (logs/orbit_check_C5K4_fixtures.log).
- [computation] Independent sampler: `indep_sample_W8.py --graph C5K4` (standard library, rules built from the definition, no enumerator code) drew 5 000 integer weight vectors (seed 530, 0 redraws for ties). They gave 3 620 distinct classes, all in the list of 40 538 (logs/indep_sample_C5K4.log, PASS, 3.5 min).
- `bern` (logs/bern_C5K4_00.log … bern_C5K4_63.log, the class list in 64 interleaved chunks rules[i::64], each with --crosscheck, 4–6 at a time): all 64 chunks say ALL VERIFIED with rc 0, and their rule counts sum to 40 538, the whole list (each chunk file equals rules[i::64] of the committed list). 34 047 classes pass on the whole box [0,1]⁹; the other 6 491 need 5 or 7 boxes at subdivision depth ≤ 2 (histogram {1: 34 047, 5: 2 629, 7: 3 862}). Each chunk's self-test cross-checks the Bernstein coefficients of every 50th rule against bern_check_g.py. The chunks took 329–514 s each, 29 086 chunk-s in all (4–6 at a time, load ~10–17).
- Negative control (logs/bern_C5K4_neg.log): with K = 19/10 on every 40th class (rules[::40], 1 014 classes, a sample), all 1 014 fail at a box corner, and the run ends NOT ALL VERIFIED with rc 1 (254 s). The failure is genuine, since the bound 2 is attained: at the corner π = e₅, ρ₅ = 1, the other ρ_v vanish, and γ₅ = 1 for every maximal rule, so x(rim) + 2x(Q) = 2 > 19/10.

**Corollary J5‴ [proved from J5K4, J5K3, J5, antihole Theorem W, cmax Theorem 2 and Lemma 1a].** Let P be a perfect graph with ω(P) ≤ 4. Every rule on C₅ ∨ P has the clique value at every π.
*Proof.* As for Corollary J5″ (§5c): every nontrivial facet of C₅ ∨ P is a clique facet or x(C₅)/2 + x(Q) ≤ 1 for a maximal clique Q of P, supported on C₅ ∨ K_{|Q|} with |Q| ≤ 4. For |Q| = 4 this is Theorem J5K4; the smaller cases are W₅, J5 and J5K3. Lemma 1a of ../cmax transfers each to C₅ ∨ P. ∎
- Corollary J5″ is the case ω ≤ 3.
- The #530 constant is unchanged.

## 6. Float hill-climb [numerical, best point rechecked exactly]

`climb JOIN --starts 60 --iters 1500` (seed 1) maximizes the float gauge sum for the generic maximum rule over (log a, logit π). It rounds the best point to π ∈ (1/10⁶)ℤ and recomputes it exactly. Results: `logs/climb_*.log` (see the table filled in below).

| join | best float value | exact value at the rounded point | margin | wall |
|---|---|---|---|---|
| W₅ | 0.999999999997 | 0.999999999997 | 2.8e-12 | 63 s |
| C₅ ∨ K₂ | 0.999999999997 | 0.999999999997 | 2.8e-12 | 74 s |
| W₇ | 0.999999999989 | 0.999999999989 | 1.1e-11 | 189 s |
| C̄₇ ∨ K₁ | 1.000000000000 | 1 − 2.7e-15 | 2.7e-15 | 166 s |
| C₅ ∨ C₅ | 0.999999999996 | 0.999999999996 | 3.7e-12 | 200 s |

**No violation.** Every climb ends at the edge of its search box: each π_v is at the logit clip (1.2e-4 or 0.99988) or nearly so, with a few interior coordinates.
At a 0/1 vector π the rule's set is fixed, so the value tends to w(f(V′))/w₀ ≤ 1 on the induced subgraph of the present vertices, with equality for a tight stable set. The climb is just finding such a corner.
The climb reports only its best point, so this says nothing about interior local maxima. It is search evidence only.

## 7. Rerun

```
cd experiments/erdos530/upper-marginal-sharp/join
python3 -B join_check.py slack
python3 -B join_check.py p3
for j in W5 C5K2 W7 A7K1 C5C5; do python3 -B join_check.py facets $j; python3 -B join_check.py rules $j; done
for j in W5 C5K2 W7 A7K1 C5C5; do python3 -B join_check.py climb $j --starts 60 --iters 1500; done
# §5a (needs numpy + scipy, like ../antihole); the jobs directory is scratch and resumable
python3 -B join_exact.py enum C5K2 logs/rules_exact_C5K2.json --workers 3 --jobs /tmp/jobs_C5K2
python3 -B join_exact.py bern C5K2 logs/rules_exact_C5K2.json --crosscheck
python3 -B join_exact.py bern C5K2 logs/rules_exact_C5K2.json 19/10     # negative control: expected rc=1
# §5b: W7 = `W8` (enum_fast.py and bern_fast.py unchanged; merge_par.py is the parallel final phase)
(cd ../antihole && python3 -B stab_check.py W8)
python3 -B join_exact.py enum W8 /tmp/rules_W8_ef.json --workers 3 --jobs /tmp/jobs_W8   # resumable; ~3 worker-h of jobs, then an ~1 h single-process final phase
python3 -B merge_par.py W8 /tmp/rules_W8.json --jobs /tmp/jobs_W8 --workers 4      # the same final phase in parallel (stop the line above after its jobs finish)
gunzip -c logs/rules_exact_W8.json.gz > /tmp/rules_W8.json                      # or use the committed class list
python3 -B join_exact.py bern W8 /tmp/rules_W8.json --crosscheck                 # logs/bern_W8_*.log ran it in 4 interleaved chunks (rules[i::4])
python3 -c "import json; r = json.load(open('/tmp/rules_W8.json')); json.dump(r[::37][:1000], open('/tmp/rules_W8_neg.json', 'w'))"
python3 -B join_exact.py bern W8 /tmp/rules_W8_neg.json 29/10                  # negative control on every 37th class: expected rc=1
python3 -B indep_sample_W8.py logs/rules_exact_W8.json.gz --samples 5000         # independent sampled membership check, 30 s
# §5c: C5K3 (enum_fast.py and bern_fast.py unchanged; `enum` installs the presolve-off LP guard, see §5c)
python3 -B join_check.py facets C5K3
python3 -B join_exact.py enum C5K3 /tmp/rules_C5K3_ef.json --workers 4 --jobs /tmp/jobs_C5K3   # resumable; stop its final phase after the jobs finish
python3 -B join_exact.py merge C5K3 /tmp/rules_C5K3.json --jobs /tmp/jobs_C5K3 --workers 4
gunzip -k logs/rules_exact_C5K3.json.gz                                          # or use the committed class list
python3 -B join_exact.py bern C5K3 logs/rules_exact_C5K3.json --crosscheck       # logs/bern_C5K3_*.log ran it in 4 interleaved chunks (rules[i::4])
python3 -I -c 'import json; r=json.load(open("logs/rules_exact_C5K3.json")); json.dump(r[::10], open("/tmp/rules_neg_C5K3.json","w"))'
python3 -B join_exact.py bern C5K3 /tmp/rules_neg_C5K3.json 19/10               # negative control on every 10th class: expected rc=1
python3 -B indep_sample_W8.py logs/rules_exact_C5K3.json.gz --graph C5K3 --samples 5000
python3 -B join_exact.py bern C5K2 logs/rules_exact_C5K2.json --crosscheck       # regression after the C5K3 edit
# §5d: A7K1 = C̄₇ ∨ K₁ (enum_fast.py and bern_fast.py unchanged; `enum` installs the LP guard)
python3 -B join_exact.py stab A7K1
python3 -B join_exact.py enum A7K1 /tmp/rules_A7K1_ef.json --workers 3 --jobs /tmp/jobs_A7K1   # resumable; ~18 worker-h of jobs; stop its final phase after the jobs finish
python3 -B join_exact.py merge A7K1 /tmp/rules_A7K1.json --jobs /tmp/jobs_A7K1 --workers 4
gunzip -k logs/rules_exact_A7K1.json.gz                                          # or use the committed class list
python3 -B join_exact.py bern A7K1 logs/rules_exact_A7K1.json --crosscheck       # logs/bern_A7K1_*.log ran it in 32 interleaved chunks, chunk i = rules[i::32]
python3 -I -c 'import json; r=json.load(open("logs/rules_exact_A7K1.json")); json.dump(r[::300], open("/tmp/rules_neg_A7K1.json","w"))'
python3 -B join_exact.py bern A7K1 /tmp/rules_neg_A7K1.json 19/10               # negative control on every 300th class: expected rc=1
python3 -B indep_sample_W8.py logs/rules_exact_A7K1.json.gz --graph A7K1 --samples 5000
mkdir /tmp/gc && cp /tmp/jobs_A7K1/frontier.json /tmp/gc/ && (cd /tmp/gc && LP_GUARD=1 python3 -B $OLDPWD/enum_jobs.py A7K1 . 1 197 237 296 385 617 879 1326 1497 1617 2078)
python3 -B cmp_jobs.py /tmp/jobs_A7K1 /tmp/gc                                     # guard check: 10 of 10 identical
```

For the §5e pilot, run the following in the same join directory. It writes a fresh
depth-18 frontier, stops the single enumeration worker when the frontier is ready,
and runs the 20 sampled jobs. It checks each witness directly using the 15
stable sets. Set `C5K4_JOBS='458 1837 3222'` for the three-job replay.
Set `C5K4_DIR` to an existing pilot directory to reuse its finished jobs.

```sh
c5k4_dir=${C5K4_DIR:-$(mktemp -d)}
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LP_GUARD=1
python3 -B join_exact.py stab C5K4
python3 -B - "$c5k4_dir" ${C5K4_JOBS:-} <<'PY'
import hashlib
import itertools
import json
import math
import random
import statistics
import subprocess
import sys
from pathlib import Path

import numpy as np

work = Path(sys.argv[1]).resolve()
cmd = [sys.executable, "-Bu", "join_exact.py", "enum", "C5K4",
       str(work / "rules.json"), "--jobs", str(work), "--workers", "1"]
with subprocess.Popen(cmd, stdout=subprocess.PIPE, text=True) as proc:
    for line in proc.stdout:
        print(line, end="", flush=True)
        if line.startswith("jobs to run "):
            proc.terminate()
            break
    else:
        raise RuntimeError("enumerator stopped before reporting the frontier")

frontier = json.loads((work / "frontier.json").read_text())
N = len(frontier)
# Pairs in mask order. Each edge branches on its two singleton choices.
edges = [(u, v) for v in range(9) for u in range(v) if v >= 5 or v - u in (1, 4)]
first_edges = edges[:18]
prefixes = {tuple(w[v] > w[u] for u, v in first_edges)
            for w in itertools.permutations(range(9))}
assert len(prefixes) == N == 6120 and prefixes == {tuple(ch) for ch, _ in frontier}
sample = sorted(random.Random(530).sample(range(N), 20))
ids = sorted(map(int, sys.argv[2:])) or sample
assert len(ids) == len(set(ids)) and set(ids) <= set(sample)
subprocess.run([sys.executable, "-Bu", "enum_jobs.py", "C5K4", str(work), "2",
                *map(str, ids)], check=True)

# The empty set, nine singletons and five nonadjacent rim pairs, in mask order.
stable = sorted([0] + [1 << v for v in range(9)] +
                [(1 << v) | (1 << ((v + 2) % 5)) for v in range(5)])
bits = np.array([[(s >> v) & 1 for v in range(9)] for s in stable], dtype=np.int64)
branches = []
for subset in sorted(range(512), key=lambda x: (x.bit_count(), x)):
    allowed = [s for s in stable if s & subset == s]
    maximal = [stable.index(s) for s in allowed
               if not any(s != t and s & t == s for t in allowed)]
    if len(maximal) > 1:
        branches.append(maximal)
assert len(branches) == 497

times = []
for i in ids:
    job = json.loads((work / f"job_{i:05d}.json").read_text())
    assert job["job"] == i and job["prefix"] == frontier[i][0]
    choices, weights = zip(*job["leaves"])
    rows = [bytes(row) for row in choices]
    assert len(set(rows)) == len(rows)
    recorded = np.asarray(choices)
    assert recorded.shape == (len(rows), len(branches))
    assert (recorded[:, :18] == job["prefix"]).all()
    a = np.asarray(weights)
    assert a.dtype.kind in "iu" and a.min() >= 1 and a.max() <= (2**63 - 1) // 9
    scores = a.astype(np.int64) @ bits.T
    for b, maximal in enumerate(branches):
        values = scores[:, maximal]
        winners = values == values.max(axis=1, keepdims=True)
        assert (winners.sum(axis=1) == 1).all()
        assert (values.argmax(axis=1) == recorded[:, b]).all()
    print(i, len(rows), job["seconds"], hashlib.sha256(b"".join(rows)).hexdigest())
    times.append(job["seconds"])
if ids == sample:
    se = N * statistics.stdev(times) * math.sqrt((1 - len(ids) / N) / len(ids))
    print("projected worker-hours", N * statistics.mean(times) / 3600, "SE", se / 3600)
PY
```

The §5e registration regressions use the two full class lists.

```sh
python3 -B join_exact.py bern C5K2 logs/rules_exact_C5K2.json --crosscheck
gzip -dc logs/rules_exact_C5K3.json.gz > "$c5k4_dir/rules_C5K3.json"
python3 -B join_exact.py bern C5K3 "$c5k4_dir/rules_C5K3.json" --crosscheck
```

W8 (§5b), at load ~12–20 on 4 cores: enum jobs about 3 worker-hours, merge_par.py 8 min with 4 processes, bern about 15 min in 4 chunks, the negative control 2 min.
A7K1 (§5d), at load ~9–20 on 4 cores: enum jobs 18.0 worker-hours (3 workers, 16 pieces), merge_par.py 20 min with 4 processes, bern about 80 min of wall time in 32 chunks, 4 at a time (8 waves), the negative control (544 classes) 31 s, the sampler 38 s, the guard check 3 min.
C5K3 (§5c), at load ~12–17 on 4 cores: enum jobs 4.88 worker-hours, merge_par.py 17 min with 4 processes, bern 7 min in 4 chunks, the negative control (953 classes) 1 min, the sampler 1 min.
slack and p3: under 1 s; facets: under 1 min in total; rules: 15–55 s each; climb: 1–3.5 min each; enum 9 min, bern under 1 min each (4 cores, load ~12). Python 3.12.3. join_check.py uses the standard library only; join_exact.py needs numpy 1.26.4 and scipy 1.11.4, as ../antihole does.

### A7K2 pilot (§5d.1)

Run these commands in the `join/` directory. The first four checks cover the single-hub control, the new facet system and both registered groups.

```sh
python3 -B join_exact.py stab A7K1
python3 -B join_exact.py stab A7K2
python3 -B join_check.py facets A7K2
python3 -B -c 'from join_exact import graph; print([(g, len(graph(g)[4])) for g in ("A7K1", "A7K2")])'
run_dir=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LP_GUARD=1
python3 -IB - "$run_dir" <<'PY'
import json, pathlib, subprocess, sys
directory = pathlib.Path(sys.argv[1])
command = [sys.executable, "-Bu", "join_exact.py", "enum", "A7K2",
           str(directory / "rules.json"), "--workers", "1", "--jobs", str(directory)]
with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as proc:
    try:
        for line in proc.stdout:
            print(line, end="")
            if line.startswith("frontier nodes (jobs)"):
                break
        else:
            raise RuntimeError("enumerator exited before saving the frontier")
    finally:
        proc.terminate()
assert len(json.loads((directory / "frontier.json").read_text())) == 8496
PY
ids=$(python3 -I -c 'import random; print(*random.Random(530).sample(range(8496), 20))')
# For a short replay in a fresh directory, set ids="550 1731 3674" here.
python3 -B enum_jobs.py A7K2 "$run_dir" 4 $ids
python3 -IB - "$run_dir" $ids <<'PY'
import hashlib, json, math, pathlib, statistics, sys
directory = pathlib.Path(sys.argv[1])
frontier = json.loads((directory / "frontier.json").read_text())
stable = sorted([0, *(1 << v for v in range(9)),
                 *((1 << i) | (1 << ((i + 1) % 7)) for i in range(7))])
branch = []
for subset in sorted(range(512), key=lambda s: (s.bit_count(), s)):
    contained = [s for s in stable if s & subset == s]
    maximal = [s for s in contained if not any(t != s and t & s == s for t in contained)]
    if len(maximal) > 1:
        branch.append(maximal)
assert len(branch) == 495
times = []
for job in sorted(map(int, sys.argv[2:])):
    row = json.loads((directory / f"job_{job:05}.json").read_text())
    assert row["job"] == job and row["prefix"] == frontier[job][0]
    leaves = row["leaves"]
    assert len({bytes(choices) for choices, _ in leaves}) == len(leaves)
    for choices, weights in leaves:
        assert len(weights) == 9 and all(type(w) is int and w > 0 for w in weights)
        assert len(choices) == 495 and choices[:18] == row["prefix"]
        value = {s: sum(w for v, w in enumerate(weights) if s >> v & 1) for s in stable}
        for c, candidates in zip(choices, branch):
            assert 0 <= c < len(candidates)
            winner = candidates[c]
            assert all(value[winner] > value[t] for t in candidates if t != winner)
    digest = hashlib.sha256(json.dumps(leaves, separators=(",", ":")).encode()).hexdigest()
    print(job, row["seconds"], len(leaves), digest)
    times.append(row["seconds"])
if len(times) == 20:
    se = statistics.stdev(times) * math.sqrt((1 - 20 / 8496) / 20)
    print("worker-hours, one sampling SE:", *(round(x * 8496 / 3600, 2)
          for x in (statistics.mean(times), se)))
PY
```

### Fundamental-domain cut and C₅ ∨ K₄ (§5f)

Run these in the `join/` directory. enum_fast.py and bern_fast.py are unchanged; `enumcut` wraps three of enum_fast.py's functions (§5f) and installs the §5c LP guard. The jobs directories are scratch and resumable.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
cut=$(mktemp -d)
# Validation: the cut reproduces the committed class lists byte for byte. Every jobs dir gets a join_mode.json record;
# enum/enumcut refuse a dir made by the other command or with files but no record (logs/jobdir_mode_check.log);
# the claim is exclusive under concurrent and interrupted starts (≈ 4 min; logs/jobdir_claim_test.log):
python3 -B jobdir_claim_test.py --rounds 200 --cli 5
python3 -B join_exact.py enumcut C5K2 "$cut/C5K2.json" --workers 3 --jobs "$cut/jobs_C5K2"
cmp "$cut/C5K2.json" logs/rules_exact_C5K2.json
python3 -B join_exact.py enumcut C5K3 "$cut/C5K3_ef.json" --workers 4 --jobs "$cut/jobs_C5K3"   # stop its final phase after the 172 jobs finish
python3 -B join_exact.py merge C5K3 "$cut/C5K3.json" --jobs "$cut/jobs_C5K3" --workers 2
gzip -dc logs/rules_exact_C5K3.json.gz | cmp - "$cut/C5K3.json"
python3 -B join_exact.py enum C5K2 "$cut/C5K2_full.json" --workers 3 --jobs "$cut/jobs_C5K2_full"   # full search, for job-seconds (715.9)
cmp "$cut/C5K2_full.json" logs/rules_exact_C5K2.json
python3 -I -c 'import glob, json, sys; print(sum(json.load(open(f))["seconds"] for f in glob.glob(sys.argv[1] + "/job_*.json")))' "$cut/jobs_C5K2_full"
python3 -B join_exact.py merge C5K3 "$cut/C5K3w.json" --jobs "$cut/jobs_C5K3" --workers 2 --wide
cmp "$cut/C5K3.json" "$cut/C5K3w.json"
# C5K4: 220 jobs (resumable); stop the single-process final phase once all job files exist.
python3 -B join_exact.py enumcut C5K4 "$cut/C5K4_ef.json" --workers 3 --jobs "$cut/jobs_C5K4"
python3 -B measure_jobs.py "$cut/jobs_C5K4" 220                                # the 20 seed-530 (job, seconds) pairs, 1.152 ± 0.209 h; all 220: 1.991 h
python3 -B measure_jobs.py "$cut/jobs_C5K4" 2 --k 2                           # SE 0: full total, no standardized discrepancy (logs/measure_jobs_se0.log)
python3 -B join_exact.py merge C5K4 "$cut/C5K4.json" --jobs "$cut/jobs_C5K4" --workers 4
gzip -dc logs/rules_exact_C5K4.json.gz | cmp - "$cut/C5K4.json"
python3 -B orbit_sizes.py "$cut/C5K4.json" 4                                     # 9 729 120; with C5K2 (m=2) 34 360, C5K3 (m=3) 571 800
python3 -B orbit_check_C5K4.py "$cut/jobs_C5K4" "$c5k4_dir" 458 1837 3222        # full jobs from the §5e pilot block above; PASS, rc 0
python3 -B indep_sample_W8.py logs/rules_exact_C5K4.json.gz --graph C5K4 --samples 5000
# bern in 64 interleaved chunks rules[i::64] (logs/bern_C5K4_00.log ... _63.log), 4-6 at a time:
for i in $(seq 0 63); do
  python3 -I -c 'import json, sys; r = json.load(open(sys.argv[1])); i = int(sys.argv[2]); json.dump(r[i::64], open(sys.argv[3], "w"))' \
    "$cut/C5K4.json" "$i" "$cut/chunk_$i.json"
  python3 -B join_exact.py bern C5K4 "$cut/chunk_$i.json" --crosscheck          # each: ALL VERIFIED, rc 0
done
python3 -I -c 'import json, sys; r = json.load(open(sys.argv[1])); json.dump(r[::40], open(sys.argv[2], "w"))' "$cut/C5K4.json" "$cut/neg.json"
python3 -B join_exact.py bern C5K4 "$cut/neg.json" 19/10                         # negative control: expected rc=1
```

C5K4 cut (§5f), at load ~10–20 on 4 cores: enum jobs 1.99 worker-hours (3 workers), merge_par.py 4 min with 4 processes, bern 8.1 chunk-hours (329–514 s each) in 64 chunks, the negative control (1 014 classes) 4 min, the sampler 3.5 min, orbit_sizes.py under 1 min, orbit_check_C5K4.py about 1 min. C5K2 cut: 76 worker-s; C5K3 cut: 777 worker-s, merge 1–2 min; full C5K2 rerun 716 worker-s, 12 min wall.

## 8. What remains open

- The cone lemma. For every rule (C) at π_h = 1 it is E max(W, t) ≤ √(Ψ_G(a)² + t²) (Proposition C, the every-rule case). For maximum rules (C_max) it is E M + π_h E[1{m ≤ 1}(t − M)₊] ≤ √(Ψ_G(a)² + c_h t²) (Proposition C′). Both are tight on K₂, so a proof can't lose anything in the clique case.
- The joins with non-clique facets on both sides (C₅ ∨ C₅ is the smallest).
- C̄₇ ∨ K₁ is done (§5d, 18 worker-hours of enumeration), which gives C̄₇ ∨ K̄_m. (W₇ is done, §5b; its enumeration needed about 3 worker-hours of jobs, and merge_par.py makes the final phase parallel, which is what ../antihole/NOTES.md asks for before C₁₁.) C₅ ∨ K₃ is done (§5c), which gives C₅ ∨ P for every perfect P with ω(P) ≤ 3 (Corollary J5″). C₅ ∨ K₄ is done (§5f, with a fundamental-domain cut), which gives ω(P) ≤ 4 (Corollary J5‴); C₅ ∨ K₅ is next.
