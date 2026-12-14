# (C_max) on the 5-wheel, and what it adds (the 7-antihole is still running)

Task t-656776cb65. Builds on [../cmax/NOTES.md](../cmax/NOTES.md) (t-788385d4bd): its notation (§0), Lemmas 1a–1d and Theorem 2 (C₅) are used unchanged. The open core is (C_max) of [../NOTES.md](../NOTES.md) §9.

**Result.** Every rule (randomized included, so in particular every maximum rule) has the clique value at **every** retention vector π ∈ [0,1]^V on
- **the 5-wheel W** (C₅ plus a hub adjacent to the whole rim; `W6` in the scripts) (Theorem W). This is the first case whose stable-set polytope has a facet with a coefficient other than 0/1: the odd-wheel inequality x(rim) + 2x(hub) ≤ 2.

So (C) and (C_max) of ../NOTES.md §9 hold on W. W is not in the class 𝒢 of ../cmax/NOTES.md Cor. 3: it is imperfect and has no clique cutset.
**Not finished: co-C₇ = C̄₇**, the odd antihole on 7 vertices (§2). Its STAB is checked, but the enumeration of its generic maximum-weight rules did not finish within a 40-minute cap, so Theorem A below is **not** proved here.
With a spanning-subgraph transfer (Lemma S) this gives the clique value for every rule on a larger class (Corollary 4), including every h-perfect graph on at most 8 vertices.
This does **not** change the #530 constant (§5).

Labels:
- **[proved]**: the paper proof is in this file (or in ../cmax/NOTES.md, cited by lemma number).
- **[exact computation]**: rational arithmetic, exhaustive enumeration, with exact certificates.
- **[numerical]**: floating point. Evidence, not proof. (Nothing in this file relies on it.)
- **[not finished]**: a computation that was started but did not complete; nothing is claimed from it.

Scripts are in this folder: `graphs.py` (the named graphs), `stab_check.py`, `enum_rules_g.py`, `bern_check_g.py`. They generalize ../cmax/stab_facets.py, enum_rules.py and bern_check.py from cycles to any graph of graphs.py, and from the rank inequality to any inequality with nonnegative weights.
`./run_all.sh` reruns the finished checks (A5 = C₅ as a sanity check against ../cmax, W6, and Lemma 2a's `stab_check.py A7`) and writes `logs/*.log`, each ending with its command line, exit code and wall time. A failed stage stops it with exit status 1; the 19/10 negative control counts only with rc = 1 and a reported corner violation; it prints `ALL STAGES PASSED` and exits 0 otherwise. `./run_all.sh A7` starts the unfinished antihole run with the old enumerator (more than 40 minutes; see t-35a3498a34 for the fast one). It needs python3 with numpy and scipy. The LP (HiGHS) only steers the search: every leaf is certified by an exact rational weight vector and every pruned branch by an exact rational Farkas certificate.

## 1. Two lemmas [proved]

**Lemma 1e (weighted support functions).** Fix π ∈ (0,1]^V, weights w_v > 0 and k > 0. If for every generic a > 0 the maximum-a-weight rule f_a has Σ_v w_vρ_vγ_v(f_a)² ≤ k, then every rule (randomized included) has Σ_v w_vρ_vγ_v² ≤ k.
*Proof.* As Lemma 1d of ../cmax/NOTES.md, with T = {p ≥ 0 : Σ_v w_v p_v²/c_v ≤ k}. T is closed, convex and down-closed in the orthant, and h_T(a) = √(k Σ_v a_v²c_v/w_v) by Cauchy–Schwarz (attained at p_v ∝ a_vc_v/w_v). For generic a > 0, a·p(f_a) ≤ √(Σ_v a_v²c_v/w_v)·√(Σ_v w_vp_v(f_a)²/c_v) ≤ h_T(a). The rest of the proof (separation, density of generic a, continuity) is unchanged. ∎

**Boundary π.** For a fixed rule f (a map X ↦ f(X), possibly with extra randomness), each γ_v is a polynomial in π. So an inequality Σ_v w_vρ_vγ_v² ≤ k that holds for every rule on (0,1]^V holds on [0,1]^V by continuity.

**Lemma S (spanning subgraphs).** Let U ⊆ V, and let H be a graph on the vertex set U whose edges are all edges of G (H is a spanning subgraph of G[U]). If every rule on H at every π satisfies Σ_{v∈U} w_vρ_vγ_v² ≤ k, then so does every rule on G.
*Proof.* Lemma 1a of ../cmax/NOTES.md turns a rule on G into a rule on G[U] with the same γ_v for v ∈ U, and that is a rule on H (an independent set of G[U] is independent in H). ∎

So an inequality proved for all rules on a small graph H applies on every U ⊆ V(G) for which G[U] **contains** H as a spanning subgraph, not only where G[U] = H.

## 2. The 7-antihole C̄₇

Vertices 0..6, with i ~ j iff j − i ≢ ±1 (mod 7). α(C̄₇) = 2; its maximal cliques are the 7 triangles {i, i+2, i+4}.

**Lemma 2a [exact computation].** STAB(C̄₇) = {x ≥ 0 : x(Q) ≤ 1 for the 7 triangles Q, x(V) ≤ 2}. (Classical: antiwebs are rank-perfect, Wagler 2004.)
`stab_check.py A7` solves every choice of 7 of the 15 constraints in Fractions (6435 systems) and finds 15 vertices, exactly the 15 stable sets (∅, 7 singletons, 7 non-edges {i, i+1}).

**Lemma 2b [not finished].** The claim would be: on C̄₇, for every π ∈ [0,1]⁷ and every generic maximum-a-weight rule, Σ_v ρ_vγ_v² ≤ 2.
- `enum_rules_g.py A7` (a DFS over the 113 subsets X with more than one maximal independent subset, up to 7 choices each; C₇ has 99, the 5-wheel 52) ran from 20:19 to 20:59 UTC on 2026-12-14 at load about 7 on 4 cores and was stopped by its 40-minute cap **before the DFS finished** (it prints nothing until then). For comparison the 5-wheel's DFS took 440 s (128 086 LPs) and C₇'s about 300 s.
- So no rule count and no Bernstein check for C̄₇ are claimed. `bern_check_g.py` already handles A7 (rank inequality, 3⁷ coefficients per box), so once the rule list exists the check is the same as for W.
- The bound 2 would be attained: at π_0 = π_1 = 1 with {0, 1} always chosen, ρ_0γ_0² + ρ_1γ_1² = 2.

**Theorem A [conditional on Lemma 2b].** If Lemma 2b holds, then for every π ∈ [0,1]⁷ and every rule on C̄₇, (ρ_vγ_v²)_v ∈ STAB(C̄₇), by the same proof as Theorem W: triangles by the clique case through Lemma 1a, the rank inequality by Lemma 2b, Lemma 1d (k = 2) and continuity.

## 3. The 5-wheel W

Rim 0..4 (a 5-cycle), hub 5 adjacent to all of 0..4. α(W) = 2; its maximal cliques are the 5 triangles {i, i+1, 5}.

**Lemma 3a [exact computation].** STAB(W) = {x ≥ 0 : x(Q) ≤ 1 for the 5 triangles, x(rim) ≤ 2, x(rim) + 2x_5 ≤ 2}.
`stab_check.py W6`: 1716 systems (6 of 13 constraints), 12 vertices, exactly the 12 stable sets. Each listed inequality is valid and tight at some stable set.

**Lemma 3b [exact computation].** On W, for every π ∈ [0,1]⁶ and every generic maximum-a-weight rule, Σ_{v rim} ρ_vγ_v² + 2ρ_5γ_5² ≤ 2.
- `enum_rules_g.py W6`: 52 branching subsets, **2070 rules, 207 up to the 10 symmetries of the rim** (128 086 LP calls; 124 940 pruned branches, each with an exact Farkas certificate).
- `bern_check_g.py W6` (weights 1 on the rim, 2 on the hub; 3⁶ coefficients per box): ALL VERIFIED. 173 of the 207 classes need no bisection (every coefficient on the whole box is ≥ 0); 16 need 5 boxes and 18 need 7.
- Negative control with 19/10 in place of 2: a corner violation, rc = 1 (logs/bern_W6_neg.log). The bound is attained by the hub alone: π_5 = 1 and f always picks the hub when present gives 2ρ_5γ_5² = 2.

**Theorem W [Lemmas 1a, 1e, 3a, 3b; ../cmax Theorem 2].** For every π ∈ [0,1]⁶ and every rule on W, (ρ_vγ_v²)_v ∈ STAB(W).
*Proof.* Triangles: the clique case through Lemma 1a. Rim rank: the rim induces C₅, so Theorem 2 of ../cmax/NOTES.md applies through Lemma 1a. Wheel inequality: Lemma 3b and Lemma 1e (w = (1,1,1,1,1,2), k = 2, all w_v > 0) on (0,1]⁶, and continuity on the boundary. ∎

## 4. Consequences [proved from Theorem W, ../cmax Theorem 2 and the C₇ result there]

Proved inequalities for every rule, at every π, on every graph G (by Lemma S):
- (i) x(U) ≤ 2 for every 5-set U such that G[U] has a Hamiltonian cycle (from C₅);
- (ii) x(U) ≤ 3 for every 7-set U such that G[U] has a Hamiltonian cycle (from C₇, ../cmax/NOTES.md §3);
- (iv) x(U∖h) + 2x_h ≤ 2 for every 6-set U with a vertex h adjacent to all of U∖h and G[U∖h] Hamiltonian (Theorem W);
- (v) x(Q) ≤ 1 for every clique Q (../NOTES.md §5).
Here x_v = ρ_vγ_v².

**Corollary 4.** Every rule has the clique value at every π (so (C) and (C_max) hold) on every graph G whose STAB(G) is given by x ≥ 0 and inequalities of types (i), (ii), (iv) and (v). In particular:
- (a) every **h-perfect** graph (STAB given by clique and odd-cycle inequalities) whose odd cycles all have length ≤ 7, e.g. every h-perfect graph, hence every t-perfect graph, on at most 8 vertices. An odd-cycle inequality x(V(C)) ≤ (|C|−1)/2 is a clique inequality for |C| = 3 and of type (i) or (ii) for |C| = 5, 7.
- (b) the class 𝒢₂: the smallest class containing all perfect graphs, C₅, C₇ and W, closed under clique-sums and induced subgraphs (as ../cmax/NOTES.md Cor. 3, with Corollary 1c there for clique-sums).
- 𝒢₂ is strictly larger than 𝒢: it contains W, and e.g. two 5-wheels glued along a triangle.
- Once Lemma 2b is settled, type (iii) x(U) ≤ 2 for every 7-set U whose G[U] contains C̄₇ as a spanning subgraph (the complement of G[U] is a subgraph of a 7-cycle) joins the list, and C̄₇ joins 𝒢₂.

## 5. What this gives for #530

- **No change to the constant.** The unconditional coefficient is still √(2/3) (../NOTES.md §7). The 1/√2 limit needs Lemma 1 at q/(2−q) for the one maximum rule Lemma 2 uses, on every terminal graph G_q the upper-push chain meets.
- **If (C_max) holds only on the terminal graphs** (the question of this task): the chain applies Lemma 1 only to the rule on the terminal graph at hand (../NOTES.md §7, §9), so (C_max), or even Lemma 1 at c(q) = q/(2−q) for that rule, on all terminal graphs already gives limsup ℓ(N)/√N ≤ lim 1/√(2−q) = **1/√2 ≈ 0.7071**. A constant c(q) with c(q)/q → κ on the terminal graphs gives √κ. Nothing here shows that terminal graphs lie in 𝒢₂ or in the class of Corollary 4, so this file proves no new #530 bound. Characterizing the terminal graphs is attack B (t-847ae0609d, open when this was written).
- **Relation to the sibling attacks** (as of thread entries 39761, 39767): attack C (t-082a71beaf, cc-amber-ibis) searches maximum rules on small graphs and skips the class 𝒢; it may also skip 𝒢₂ and the graphs of Corollary 4, which are now proved for all rules. Attack A (t-d37687eba8, cx-north-wren) reports an exact obstruction to dominating maximum rules by greedy mixtures on K₃,₃; that does not touch the results here, which hold for every rule.

## 6. What remains open

- **Odd antiholes and larger holes.** C̄₇ (§2) needs more than 40 minutes in this pure-Python DFS (one LP per node). C̄₉ has 493 branching subsets with up to 9 maximal independent subsets each, and the Bernstein check needs 3⁹ coefficients per box. Both need a faster enumerator first, e.g. warm-started LPs or a resumable DFS that saves its frontier.
- **Larger odd wheels** (C₇ plus a hub, facet x(rim) + 3x_h ≤ 3), the Petersen graph, line graphs and claw-free graphs: not attempted.
- **A paper proof.** In every case checked so far (C₅, C₇, W) most rules need no bisection: all Bernstein coefficients on the whole box are already ≥ 0 (counts in the logs). By the split-average identity of ../cmax/NOTES.md §2, a coefficient is an average over splits (X, X′) of k − |K∩R| (weighted for W). A combinatorial proof that these split averages are ≥ 0 for every rule would prove the inequality on paper, but some rules do need bisection, so the averages alone can be negative and a proof must use more than one multi-index at a time.
- **The general (C_max)** and κ < 2/3 are untouched.
