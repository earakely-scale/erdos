# (C_max) beyond perfect graphs: the 5- and 7-cycles, and clique-sums with them

Task t-788385d4bd. Builds on [../NOTES.md](../NOTES.md) (t-fa0d1ade0c), whose notation (§0) and dual form (§5) are used unchanged.

**Result.** The clique value holds for **every rule** (so (C) and (C_max) of ../NOTES.md §9 hold) at **every** retention vector π, on
- the 5-cycle and the 7-cycle (Theorem 2: exact computation plus the paper reductions of §1), and
- every graph built from perfect graphs, C₅ and C₇ by clique-sums and induced subgraphs (Corollary 3). Examples: two pentagons sharing an edge or a vertex, a pentagon and a heptagon sharing an edge, or a pentagon with triangles glued on its edges.

These graphs contain an odd hole, so they are not perfect. Before this, ../NOTES.md §9 had the result for cliques and perfect graphs only.
This is not the κ < 2/3 bound, and it does not change the #530 constant. The general case is still open (§4).

Labels:
- **[proved]**: the paper proof is in this file.
- **[exact computation]**: rational arithmetic, exhaustive enumeration, with an exact certificate.
- **[numerical]**: floating point. Evidence, not proof.

Scripts are in this folder. `run_all.sh` reruns them all in about 7 minutes and writes `logs/*.log`, each ending with its command line and exit code. They need python3 with numpy and scipy. scipy is used only for the LPs in `enum_rules.py`, whose answers are all re-certified in exact rationals. The logs were produced with Python 3.12.3, numpy 1.26.4 and scipy 1.11.4. All verdicts and counts are exact and must match. Only logs/c7_sample.log (numerical, seeded) and the timings may vary.

## 0. Notation

As in ../NOTES.md §0: each vertex v is retained independently with probability π_v, X is the retained set, a rule f picks an independent f(X) ⊆ X (possibly using extra independent randomness), γ_v = P(v ∈ f(X₋ᵥ ∪ v)), p_v = π_vγ_v, ρ_v = π_v(2−π_v), c_v = π_v/(2−π_v), so p_v²/c_v = ρ_vγ_v².
"f has the clique value" means (ρ_vγ_v²)_v ∈ STAB(G). For π ≡ q this is Lemma 1 at q/(2−q) for f.

## 1. Three reductions [proved]

**Lemma 1a (restriction).** Let f be a rule on G and U ⊆ V. Then g(Z, ω) = f(Z ∪ ω) ∩ U, with Z = X ∩ U and ω = X ∖ U as the extra randomness, is a randomized rule on G[U] at retention π|_U, and γ_v^g = γ_v^f for v ∈ U. A rule on G[U] is also a rule on every spanning subgraph of G[U].
*Proof.* Z and ω are independent, f(X) ∩ U ⊆ Z is independent in G[U], and Z₋ᵥ ∪ v together with ω is X₋ᵥ ∪ v. Fewer edges, more independent sets. ∎

**Lemma 1b (gluing along a clique; Chvátal 1975).** Let G = G₁ ∪ G₂ with V₁ ∩ V₂ = Q a clique and no edge between V₁∖Q and V₂∖Q. If y|_{V₁} ∈ STAB(G₁) and y|_{V₂} ∈ STAB(G₂), then y ∈ STAB(G).
*Proof.* Take random stable sets S_i of G_i with P(v ∈ S_i) = y_v exactly (STAB is down-closed, so exact marginals can be chosen). S_i ∩ Q has at most one vertex, so its law is P(S_i∩Q = {v}) = y_v (v ∈ Q), P(S_i∩Q = ∅) = 1 − y(Q), the same for i = 1, 2. Draw T with this law, then S₁ and S₂ conditionally independently given S₁∩Q = S₂∩Q = T. S₁ ∪ S₂ is stable in G and has marginals y. ∎

**Corollary 1c.** If every rule on G₁ and every rule on G₂ has the clique value at every π, so does every rule on their clique-sum G. (Lemma 1a for U = V₁, V₂, then Lemma 1b with y = ργ².)

**Lemma 1d (support functions).** Fix π ∈ (0,1]^V, and let T = {p ≥ 0 : Σ_v p_v²/c_v ≤ k} (closed, convex, down-closed in the orthant). If for every generic a > 0 (no ties between a-weights of maximal independent sets inside any X) the unique maximum-a-weight rule f_a has Σ_v ρ_vγ_v(f_a)² ≤ k, then **every** rule, randomized included, has Σ_v ρ_vγ_v² ≤ k.
*Proof.* This is ../NOTES.md §5 for this T. Let P* be the convex hull of the marginal vectors of deterministic rules; randomized rules have marginals in P*. If x ∈ P* ∖ T, separate strictly: a·x > sup_T a·p. Since T is down-closed, a⁺ separates too, so h_{P*}(a⁺) > h_T(a⁺). But h_T(a) = √(k Σ a_v²c_v) (Cauchy–Schwarz, attained at p ∝ a·c), and h_{P*}(a) = E α_a(G_π) = a·p(f_a). For generic a > 0, a·p(f_a) ≤ √(Σa²c)·√(Σ p(f_a)²/c) ≤ h_T(a). Both sides are continuous in a and generic a are dense in the orthant, so h_{P*} ≤ h_T on a ≥ 0, a contradiction. ∎

## 2. The 5-cycle and the 7-cycle

**Lemma 2a [exact computation].** STAB(C_{2k+1}) = {x ≥ 0 : x_i + x_{i+1} ≤ 1, Σ_i x_i ≤ k} for k = 2, 3 (classical: odd cycles are t-perfect).
[stab_facets.py](stab_facets.py) solves every choice of n tight constraints in Fractions and finds that every vertex is a 0/1 stable set (C₅: 462 systems, 11 vertices; C₇: 6435 systems, 29 vertices).

**Lemma 2b [exact computation].** On C_{2k+1} with k = 2, 3, for every π ∈ [0,1]^{2k+1} and every generic maximum-a-weight rule, Σ_v ρ_vγ_v² ≤ k.
- [enum_rules.py](enum_rules.py) enumerates all generic max-a rules: a DFS over the subsets X with more than one maximal independent subset (21 for C₅, 99 for C₇), choosing the argmax and keeping the strict inequalities, scaled to margin 1 with a ≥ 1. Feasibility is by LP (HiGHS), but nothing rests on floating point. **Every leaf is re-checked exactly** at a rational point a ∈ (1/1000)ℤ: the strict inequalities hold in Fractions. **Every pruned branch has a rational Farkas certificate** that is checked exactly: some y ≥ 0, y ≠ 0, with Σ_i y_i(w(T_i) − w(S_i)) ≥ 0 coordinatewise. (If y existed and a were feasible, Σ_i y_i(w_a(T_i) − w_a(S_i)) would be ≥ 0 because a > 0, and ≤ −Σ_i y_i < 0 by the margins.) So the list is complete. Result: C₅ has 120 rules, 12 up to the dihedral group (2 039 LPs, 1 846 pruned branches, each with a certificate). This matches the founder's "all 120 MWIS rules on C₅" (thread of t-fa0d1ade0c, 38543). C₇ has **2 072 rules, 148 up to symmetry** (179 780 LPs, 176 366 certified pruned branches, about 5 min). Sampling 40 000 random a finds only 1 898 of them (logs/c7_sample.log), which is why the enumeration is exact rather than sampled.
- [bern_check.py](bern_check.py): for a fixed rule, γ_v is multilinear in π₋ᵥ, so P(π) = k − Σ_v ρ_vγ_v² has degree ≤ 2 in each variable. The script computes its Bernstein coefficients on the box exactly (Fractions) and bisects (de Casteljau) until every sub-box has all coefficients ≥ 0. Then P ≥ 0 on the box.
  - C₅: 10 of the 12 rules need no split; the other two need 5 and 7 boxes (logs/bern5.log).
  - C₇: **all 148 rules have every Bernstein coefficient ≥ 0 on the whole box**, so no split is needed (logs/bern7.log, 16 s).
- Self-tests on about every 7th rule: (i) the Bernstein form at two random rational points equals a direct exact evaluation of k − Σρ_vγ_v²; (ii) the coefficient at three random e equals the split average of the Remark below.
- Negative controls: with 19/10 (C₅) or 29/10 (C₇) in place of k, the script finds a box corner with a negative value, which is a genuine violation, and exits with rc 1 (logs/bern5_neg.log, logs/bern7_neg.log). The bound k is attained: at π_v = 1 on a maximum stable set M that the rule always chooses, Σ_{v∈M} ρ_vγ_v² = k and every other term is 0.
- The symmetry reduction is valid because the box and the inequality are invariant under relabelling the cycle.

*Remark (what the Bernstein coefficients are) [proved].* For e ∈ {0,1,2}^V, the degree-(2,…,2) Bernstein coefficient of P at e equals the average, over the 2^{#{e_u=1}} ways to put each u with e_u = 1 into exactly one of X, X′ (u with e_u = 2 go into both, u with e_u = 0 into neither), of k − |K∩R|, with K, R the two-copy sets of ../NOTES.md §1 and R = supp(e).
(γ_v has degree-1 coefficients [v ∈ f(Y+v)] at the box vertices, the product rule averages over the splits of each e_u = 1 coordinate, and ρ_v has coefficients (0,1,1).)
So the C₇ result says more: **for every max-a rule on C₇ and every pattern (both, exactly one, neither), the split-averaged two-copy count E|K∩R| is ≤ 3**, although pointwise K∩R can have conflict edges and more than 3 vertices. On C₅ this averaged statement fails for 2 of the 12 rule classes, which is why those needed bisection. A split-averaged two-copy argument is a possible route to a paper proof for all odd cycles (§4).

**Theorem 2 [Lemmas 1a–2b].** Let C = C₅ or C₇. For every π ∈ [0,1]^{V(C)} and every rule on C (randomized allowed; in particular every maximum rule), (ρ_vγ_v²)_v ∈ STAB(C). That is, (C) and (C_max) hold on C:
  E α_a(C_π) ≤ Ψ(a) and E α_a^max(C_π) ≤ Ψ(a) for all a ≥ 0.
*Proof.* Let C = C_{2k+1}. By Lemma 2a it suffices to check the edge inequalities and the rank inequality Σ ≤ k.
- Edges: each edge is a clique K₂, and the clique case holds for every rule at every π (../NOTES.md §5); apply it through Lemma 1a.
- Rank: for π ∈ (0,1]^{2k+1}, Lemma 2b and Lemma 1d. If some π_v = 0, then v is never present, ρ_v = 0, and the rule is a rule on C − v = P_{2k}. Its k disjoint edges cover it, so the edge bounds give Σ ≤ k.
- Finally, (C) is the dual form of "every rule has the clique value" (../NOTES.md §5), and (C_max) is the special case of maximum rules. ∎

**Corollary 3 [proved from Theorem 2].** Let 𝒢 be the smallest class that contains all perfect graphs, C₅ and C₇ and is closed under clique-sums (gluing two members along a common clique, with no edges between the two sides) and induced subgraphs of members. Every rule on every G ∈ 𝒢 has the clique value at every π. So (C) and (C_max) hold on 𝒢.
- Perfect graphs at every π: a fractional clique cover y of w gives Σ_v w_vρ_vγ_v² ≤ Σ_K y_K Σ_{v∈K} ρ_vγ_v² ≤ Σ_K y_K = α_w(G) by the clique case and Lemma 1a (the homogeneous version is the corollary in ../greedy/NOTES.md; the same lines work for any π).
- C₅, C₇: Theorem 2. Clique-sums: Corollary 1c. Induced subgraphs: Lemma 1a (a rule on G[U] extends to G by ignoring V∖U; vertices outside U then have γ = 0).
- 𝒢 contains imperfect graphs, e.g. two pentagons sharing an edge, C₅ and C₇ sharing a vertex, or C₅ and C₄ sharing an edge (one of the "named non-perfect graphs" of ../NOTES.md §4).

## 3. Longer cycles: cost

C₉ has 255 comparison forms (C₅: 15, C₇: 63). The certified enumeration grew from 2 039 LPs (C₅, 3 s) to 179 780 (C₇, 5 min). Extrapolated, C₉ would take hours, so it was not run. The Bernstein step itself is cheap (C₇: 16 s for 148 rules).
*Update (t-999d5a5e8d):* C₉ was later run with the fast enumerator of ../antihole/NOTES.md §2. It has 34 242 generic maximum rules, and all of them satisfy x(V) ≤ 4 with no bisection, so the conjecture of §4 holds for k = 4 too (../antihole/NOTES.md §7).

## 4. What remains open

- **Odd cycles in general.** Conjecture: Σ_v ρ_vγ_v² ≤ k for every rule on C_{2k+1} and every π. It is proved here for k ≤ 3 (k = 1 is the triangle, a clique). k = 4 (C₉) is proved by exact computation in ../antihole/NOTES.md §7. With Lemmas 1a–1d, it would give the clique value for every rule on every **h-perfect** graph (STAB given by clique and odd-cycle inequalities), which includes all t-perfect graphs such as series-parallel graphs. A paper proof would need an argument that is not an edge cover: the edge inequalities alone only give (2k+1)/2.
  For S = K∩R of ../NOTES.md §1, any S ⊊ V(C_{2k+1}) satisfies |S| = m(S) + e(S), where m(S) ≤ k is the number of path components and e(S) the number of edges inside S. So E|S| ≤ k follows if E e(S) ≤ E(k − m(S)): the expected number of conflict edges must be paid for by the expected number of missing components. That is not proved. The Remark in §2 suggests averaging over splits first, which works for every rule on C₇ but not on C₅.
- **The general (C_max), and κ < 2/3** (the task's main targets) are untouched by this file.
