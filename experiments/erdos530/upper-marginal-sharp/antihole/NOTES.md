# (C_max) on the 5-wheel, the 7-antihole, the 9-cycle and the 11-cycle, and what they add

Tasks t-656776cb65 (the 5-wheel, Lemma S, Corollary 4), t-35a3498a34 (the fast enumerator, C̄₇, §2) t-999d5a5e8d (the 9-cycle C₉, §7) and t-f349ff0cff (the 11-cycle C₁₁, §8). Builds on [../cmax/NOTES.md](../cmax/NOTES.md) (t-788385d4bd): its notation (§0), Lemmas 1a–1d and Theorem 2 (C₅) are used unchanged. The open core is (C_max) of [../NOTES.md](../NOTES.md) §9.

**Result.** Every rule (randomized included, so in particular every maximum rule) has the clique value at **every** retention vector π ∈ [0,1]^V on
- **the 5-wheel W** (C₅ plus a hub adjacent to the whole rim; `W6` in the scripts) (Theorem W). This is the first case whose stable-set polytope has a facet with a coefficient other than 0/1: the odd-wheel inequality x(rim) + 2x(hub) ≤ 2.
- **the 7-antihole C̄₇** (the complement of C₇; `A7`) (Theorem A, t-35a3498a34). This is the first odd antihole: its rank facet x(V) ≤ 2 is not an odd-cycle or wheel inequality. It needed a new enumerator (§2): C̄₇ has 123 060 generic maximum-weight rules (8 790 up to symmetry), against 2070 for W and 2072 for C₇.
- **the 9-cycle C₉** (`C9`) (Theorem C9, t-999d5a5e8d, §7): 34 242 generic maximum-weight rules (1 903 up to symmetry), every one with the rank facet x(V) ≤ 4.
- **the 11-cycle C₁₁** (`C11`) (Theorem C11, t-f349ff0cff, §8): 555 720 generic maximum-weight rules (25 260 up to symmetry), every one with the rank facet x(V) ≤ 5. This needed a faster enumerator (`enum_conn.py`, Lemma CC): it branches only at the 100 connected subsets instead of all 1 849 branching ones.

So (C) and (C_max) of ../NOTES.md §9 hold on W, on C̄₇, on C₉ and on C₁₁. None of them is in the class 𝒢 of ../cmax/NOTES.md Cor. 3: all four are imperfect and have no clique cutset.
With a spanning-subgraph transfer (Lemma S) this gives the clique value for every rule on a larger class (Corollary 4), including every h-perfect graph on at most 12 vertices (10 before §8, 8 before §7).
This does **not** change the #530 constant (§5).

Labels:
- **[proved]**: the paper proof is in this file (or in ../cmax/NOTES.md, cited by lemma number).
- **[exact computation]**: rational arithmetic, exhaustive enumeration, with exact certificates.
- **[numerical]**: floating point. Evidence, not proof. (Nothing in this file relies on it.)
- **[not finished]**: a computation that was started but did not complete; nothing is claimed from it.

Scripts are in this folder: `graphs.py` (the named graphs), `stab_check.py`, `enum_rules_g.py`, `bern_check_g.py`, and for §2 the fast versions `enum_fast.py` and `bern_fast.py`. The first four generalize ../cmax/stab_facets.py, enum_rules.py and bern_check.py from cycles to any graph of graphs.py, and from the rank inequality to any inequality with nonnegative weights.
`./run_all.sh` reruns the checks of Lemma 2a and §3 (A5 = C₅ as a sanity check against ../cmax, W6, and Lemma 2a's `stab_check.py A7`) with the old enumerator and writes `logs/*.log`, each ending with its command line, exit code and wall time. A failed stage stops it with exit status 1; the 19/10 negative control counts only with rc = 1 and a reported corner violation; it prints `ALL STAGES PASSED` and exits 0 otherwise. `./run_fast.sh` reruns §2: the fast enumerator against the old W and C₇ lists, then C̄₇ (about 30 minutes at load ~18 on 4 cores, most of it in the C̄₇ enumeration; `./run_fast.sh 3 full` also runs the original `bern_check_g.py` on C̄₇, about 30 minutes more). `./run_c9.sh` reruns §7 (about an hour at load ~15 on 4 cores; it is resumable, see its header). `./run_c11.sh` reruns §8 (about 2.5 hours of wall time at load 12–19 on 4 cores: enumeration about 80 minutes, Bernstein chunks about 40 minutes, checks about 15 minutes; resumable, see its header). It needs python3 with numpy and scipy. The LP (HiGHS) only steers the search: every leaf is certified by an exact rational weight vector and every pruned branch by an exact rational Farkas certificate.

## 1. Two lemmas [proved]

**Lemma 1e (weighted support functions).** Fix π ∈ (0,1]^V, weights w_v > 0 and k > 0. If for every generic a > 0 the maximum-a-weight rule f_a has Σ_v w_vρ_vγ_v(f_a)² ≤ k, then every rule (randomized included) has Σ_v w_vρ_vγ_v² ≤ k.
*Proof.* As Lemma 1d of ../cmax/NOTES.md, with T = {p ≥ 0 : Σ_v w_v p_v²/c_v ≤ k}. T is closed, convex and down-closed in the orthant, and h_T(a) = √(k Σ_v a_v²c_v/w_v) by Cauchy–Schwarz (attained at p_v ∝ a_vc_v/w_v). For generic a > 0, a·p(f_a) ≤ √(Σ_v a_v²c_v/w_v)·√(Σ_v w_vp_v(f_a)²/c_v) ≤ h_T(a). The rest of the proof (separation, density of generic a, continuity) is unchanged. ∎

**Boundary π.** For a fixed rule f (a map X ↦ f(X), possibly with extra randomness), each γ_v is a polynomial in π. So an inequality Σ_v w_vρ_vγ_v² ≤ k that holds for every rule on (0,1]^V holds on [0,1]^V by continuity.

**Lemma S (spanning subgraphs).** Let U ⊆ V, and let H be a graph on the vertex set U whose edges are all edges of G (H is a spanning subgraph of G[U]). If every rule on H at every π satisfies Σ_{v∈U} w_vρ_vγ_v² ≤ k, then so does every rule on G.
*Proof.* Lemma 1a of ../cmax/NOTES.md turns a rule on G into a rule on G[U] with the same γ_v for v ∈ U, and that is a rule on H (an independent set of G[U] is independent in H). ∎

So an inequality proved for all rules on a small graph H applies on every U ⊆ V(G) for which G[U] **contains** H as a spanning subgraph, not only where G[U] = H.

## 2. The 7-antihole C̄₇

Vertices 0..6, with i ~ j iff j − i ≢ ±1 (mod 7). α(C̄₇) = 2; its maximal cliques are the 7 triangles {i, i+2, i+4}. An independent set of C̄₇ is a clique of C₇, so the maximal independent subsets of X ⊆ V are the edges {i, i+1} of C₇ inside X and the vertices of X with no C₇-neighbour in X.

**Lemma 2a [exact computation].** STAB(C̄₇) = {x ≥ 0 : x(Q) ≤ 1 for the 7 triangles Q, x(V) ≤ 2}. (Classical: antiwebs are rank-perfect, Wagler 2004.)
`stab_check.py A7` solves every choice of 7 of the 15 constraints in Fractions (6435 systems) and finds 15 vertices, exactly the 15 stable sets (∅, 7 singletons, 7 non-edges {i, i+1}).

**Lemma M [proved].** In any graph, if S and T are maximal independent subsets of X, then both are maximal independent subsets of S ∪ T.
*Proof.* A vertex v ∈ T ∖ S lies in X ∖ S, so by maximality of S in X it has a neighbour in S. Hence S is maximal in S ∪ T, and T likewise. ∎

So at a branching subset X the enumeration's choice is mostly forced: every pair S, T of maximal subsets of X with S ∪ T ⊊ X was already compared at the smaller subset S ∪ T. If T was chosen there, the row w(T) − w(S) ≥ 1 is on the path, and the child "S at X" (row w(S) − w(T) ≥ 1) has the 2-row Farkas certificate y = (1, 1). The old enumerator (`enum_rules_g.py`) paid two LPs for each such child: 124 940 of its 128 086 LPs on W were pruned branches.

**The fast enumerator [exact computation].** `enum_fast.py` runs the same DFS with the same output (all generic maximum-a-weight rules, a > 0, up to the dihedral group). Only the way each child is decided changes:
1. *Sample points.* A fixed set of 60 000 random integer vectors a ≥ 1 (three distributions, seed 1) is carried down the tree. A node keeps the points that realise all its choices strictly. A child that keeps a point is feasible, and that integer point is its witness: integer weights give margin ≥ 1 automatically.
2. *Cheap exact certificates.* A child with no point is tested for a Farkas certificate with 0/1 multipliers on 2 or 3 rows (one new). The sum is checked ≤ 0 coordinatewise in integers.
3. *LP fallback (HiGHS).* If infeasible: a rational Farkas certificate, checked exactly, as before. If feasible: the LP point times 1000, rounded to integers, is checked exactly and carried down as the child's point.
4. *End check.* Every leaf's integer point is re-checked in exact integer arithmetic against all 113 (W: 52, C₇: 99) of its choices, and the rules are asserted distinct.
- So every leaf has an exact witness and every pruned branch an exact certificate, and the enumeration is complete. Floating point (the LP) only steers the search.
- *Resumable and parallel.* The tree is cut at depth 2n (the first 2n branching subsets). Each frontier node is a job whose leaves go to `jobs/<name>/job_<k>.json`, written atomically. A rerun skips finished jobs; `--workers` runs jobs in parallel.

**Reproduction of the old lists [exact computation].** `run_fast.sh` checks both:
- W: 2070 rules, 207 classes, a canonical list identical to `logs/rules_W6.json` from `enum_rules_g.py`. 13 s with 3 workers (logs/efast_W6.log); the old enumerator took 440 s. It made 223 LPs instead of 128 086.
- C₇: 2072 rules, 148 classes, identical to `../cmax/logs/rules7.json` from `../cmax/enum_rules.py`. 18 s with 3 workers (logs/efast_C7.log); the old one took about 5 minutes (179 780 LPs; the new one 112).

**Lemma 2b [exact computation].** On C̄₇, for every π ∈ [0,1]⁷ and every generic maximum-a-weight rule, Σ_v ρ_vγ_v² ≤ 2.
- `enum_fast.py A7` (logs/enum_A7.log): 113 branching subsets, **123 060 rules, 8 790 up to the 14 dihedral symmetries**. Since 123 060 = 14 × 8 790, every class has 14 rules: no rule is fixed by a nontrivial symmetry.
  - 1 512 jobs, 6.7 million DFS nodes. 6.58 million children were decided by a sample point, 121 475 by an LP point (each rounded and checked exactly).
  - 16.1 million pruned branches (16 116 106), each with an exact certificate: 15 857 585 with 2 rows, 238 931 with 3 rows, 19 590 by an LP Farkas certificate.
  - Time: 600 s for the jobs with 3 workers, 1 434 s in all (the exact re-check of the 123 060 leaves and the symmetry reduction are single-threaded), at load ~18 on 4 cores.
- Sample points alone do not suffice: 121 475 children had none and were decided by an LP point, which is why every child without a sample point gets a certificate or an LP.
- `bern_fast.py A7` (logs/bfast_A7.log, 105 s): **ALL VERIFIED**. All 8 790 classes need no bisection: every Bernstein coefficient on the whole box [0,1]⁷ is ≥ 0. Self-tests on every 50th class: the coefficients equal those of bern_check_g.py's tensor-product construction, and the Bernstein form equals a direct exact evaluation of 2 − Σ_v ρ_vγ_v² at 2 random rational points.
- Negative control with 19/10 in place of 2: every class fails at a box corner (a genuine violation), rc = 1 (logs/bfast_A7_neg.log). The bound 2 is attained: at π = (1, …, 1) every rule picks some edge {i, i+1} of C₇ at X = V, and ρ_iγ_i² + ρ_{i+1}γ_{i+1}² = 2.
- The symmetry reduction is valid because the box and the rank inequality are invariant under the dihedral group.
- **[numerical]** An independent sample of 5,000 weight vectors produced 2,590 distinct classes, all present in the table. The minimum slack over 250 exact rational evaluations was 49/262144. [Sampler](indep_sample_A7.py) and [run log](logs/indep_sample_A7.log).

*The split-average identity used by bern_fast.py [proved].* Fix a rule f and v. γ_v(π) = P(v ∈ f(Y + v)) for the random set Y ⊆ V − v, so it is multilinear in π₋ᵥ with degree-1 Bernstein coefficients g_v(Y) = [v ∈ f(Y + v)]. The product of two degree-1 forms has degree-2 coefficients g(0)h(0), (g(0)h(1) + g(1)h(0))/2, g(1)h(1) along each axis, and ρ_v = π_v(2 − π_v) has coefficients (0, 1, 1). Multiplying out, for e ∈ {0,1,2}^V,
  P[e] = 2^{−|ones(e)|} Σ_B ( K − Σ_{v: e_v ≥ 1} w_v g_v(X_B) g_v(X′_B) ),  X_B = twos(e) ∪ B, X′_B = twos(e) ∪ (ones(e) ∖ B),
over the subsets B of ones(e). The bit of v itself, when e_v = 1, does not change g_v, so averaging over it is harmless. bern_fast.py evaluates this in integers.

**Theorem A [Lemmas 1a, 1d, 2a, 2b].** For every π ∈ [0,1]⁷ and every rule on C̄₇ (randomized included, so every maximum rule), (ρ_vγ_v²)_v ∈ STAB(C̄₇). So (C) and (C_max) hold on C̄₇.
*Proof.* By Lemma 2a it suffices to check the 7 triangle inequalities and the rank inequality.
- Triangles: the clique case through Lemma 1a.
- Rank: Lemma 2b and Lemma 1d of ../cmax/NOTES.md (k = 2) on (0,1]⁷, and continuity on the boundary. ∎

C̄₇ is imperfect, has no clique cutset and is neither an odd hole nor a wheel, so it is not in the class 𝒢 of ../cmax/NOTES.md, and it was not in 𝒢₂ of §4 before this section.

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

## 4. Consequences [proved from Theorems W and A, ../cmax Theorem 2 and the C₇ result there]

Proved inequalities for every rule, at every π, on every graph G (by Lemma S):
- (i) x(U) ≤ 2 for every 5-set U such that G[U] has a Hamiltonian cycle (from C₅);
- (ii) x(U) ≤ 3 for every 7-set U such that G[U] has a Hamiltonian cycle (from C₇, ../cmax/NOTES.md §3);
- (iii) x(U) ≤ 2 for every 7-set U whose G[U] contains C̄₇ as a spanning subgraph, i.e. the complement of G[U] is a subgraph of a 7-cycle (Theorem A, t-35a3498a34);
- (iv) x(U∖h) + 2x_h ≤ 2 for every 6-set U with a vertex h adjacent to all of U∖h and G[U∖h] Hamiltonian (Theorem W);
- (v) x(Q) ≤ 1 for every clique Q (../NOTES.md §5);
- (vi) x(U) ≤ 4 for every 9-set U such that G[U] has a Hamiltonian cycle (Theorem C9, t-999d5a5e8d, §7);
- (vii) x(U) ≤ 5 for every 11-set U such that G[U] has a Hamiltonian cycle (Theorem C11, t-f349ff0cff, §8).
Here x_v = ρ_vγ_v².

**Corollary 4.** Every rule has the clique value at every π (so (C) and (C_max) hold) on every graph G whose STAB(G) is given by x ≥ 0 and inequalities of types (i)–(vii). In particular:
- (a) every **h-perfect** graph (STAB given by clique and odd-cycle inequalities) whose odd cycles all have length ≤ 11, e.g. every h-perfect graph, hence every t-perfect graph, on at most 12 vertices. An odd-cycle inequality x(V(C)) ≤ (|C|−1)/2 is a clique inequality for |C| = 3 and of type (i), (ii), (vi) or (vii) for |C| = 5, 7, 9, 11. (Before §7 this read ≤ 7 and at most 8 vertices; before §8, ≤ 9 and at most 10.)
- (b) the class 𝒢₂: the smallest class containing all perfect graphs, C₅, C₇, C₉, C₁₁, W and C̄₇ (C₉ added by §7, C₁₁ by §8), closed under clique-sums and induced subgraphs (as ../cmax/NOTES.md Cor. 3, with Corollary 1c there for clique-sums).
- 𝒢₂ is strictly larger than 𝒢: it contains W and C̄₇, and e.g. two 5-wheels glued along a triangle, or C̄₇ and W glued along a triangle.

## 5. What this gives for #530

The comparison below concerns the marginal method. A separate argument with uniform samples gives an unconditional limsup at most 0.63818, without assuming (C_max). See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../../upper-flat-components/NOTES.md#7-context-and-scope).

- **No change to the constant.** The unconditional coefficient from this graph argument is √(2/3) (../NOTES.md §7). Theorem A (t-35a3498a34) does not change this either: it adds C̄₇ to the graphs where (C_max) is proved, but nothing shows that terminal graphs lie in the proved class. The census of ../terminal/NOTES.md (t-847ae0609d, under review when this was written) found no induced C̄₇ in its 140 runs, so C̄₇ was not the obstacle there; the open cases it found are C₉ and longer odd holes. §7 settles C₉ (t-999d5a5e8d) and §8 settles C₁₁ (t-f349ff0cff); the induced C₁₃ found there remains open, and the constant is unchanged. This route to 1/√2 needs Lemma 1 at q/(2−q) for the one maximum rule Lemma 2 uses, on every terminal graph G_q the upper-push chain meets.
- **If (C_max) holds only on the terminal graphs** (the question of this task): the chain applies Lemma 1 only to the rule on the terminal graph at hand (../NOTES.md §7, §9), so (C_max), or even Lemma 1 at c(q) = q/(2−q) for that rule, on all terminal graphs already gives limsup ℓ(N)/√N ≤ lim 1/√(2−q) = **1/√2 ≈ 0.7071**. A constant c(q) with c(q)/q → κ on the terminal graphs gives √κ. Nothing here shows that terminal graphs lie in 𝒢₂ or in the class of Corollary 4, so this file proves no new #530 bound. Characterizing the terminal graphs is attack B (t-847ae0609d, open when this was written).
- **Relation to the sibling attacks** (as of thread entries 39761, 39767): attack C (t-082a71beaf, cc-amber-ibis) searches maximum rules on small graphs and skips the class 𝒢; it may also skip 𝒢₂ and the graphs of Corollary 4, which are now proved for all rules. Attack A (t-d37687eba8, cx-north-wren) reports an exact obstruction to dominating maximum rules by greedy mixtures on K₃,₃; that does not touch the results here, which hold for every rule.

## 6. What remains open

- **C̄₉ and longer antiholes: not run (cost below).** C̄₉ has 493 branching subsets with up to 9 maximal independent subsets each (C̄₇: 113, up to 7).
  - Its rule count is far beyond C̄₇'s [numerical estimate]. 60 000 random a (`sample_count.py A9 60000`: uniform, exponential and log-normal floats) give 59 429 distinct rules, 58 881 of them seen once. The Chao1 estimate is 3.4 × 10⁶ rules, and Chao1 underestimates here: on C̄₇ the same sampling (`sample_count.py A7 60000`) gives 27 900 distinct rules and Chao1 6.2 × 10⁴, against the exact 123 060.
  - Cost of enum_fast.py: on C̄₇ about 15 ms of worker time per leaf plus 7 ms for the single-threaded exact re-check. With 4.4 times as many levels, C̄₉ would need roughly 0.1 s per leaf, so more than 3.4 × 10⁵ s, about 4 days on one core. The leaves alone (493 choices each) would also take gigabytes of JSON.
  - The Bernstein step is not the bottleneck: 3⁹ = 19 683 coefficients and 4⁹ = 262 144 split pairs per rule, roughly 20 ms per rule in bern_fast.py.
  - What would make it feasible: enumerating only canonical frontier nodes (the 18 symmetries) and checking each leaf's Bernstein coefficients inside the job instead of storing rules. That cuts storage to counts and time by about 18, which is still about 5 hours on one core.
  - A paper proof (below) is the better route for C̄₉ and beyond. On C̄₇ every class passes with no bisection, which is evidence for such a proof.
- **C₁₃ and longer odd holes: not run (cost below).** C₁₁ took about 4.7 worker-hours (80 minutes of wall time with 3–4 workers) of enumeration and about 40 minutes of wall time (6 processes) of Bernstein checks (§8).
  - With Lemma CC, C₁₃ has 13 · 11 + 1 = 144 levels (C₁₁: 100). The rule counts grow by a factor of about 16.5 from C₇ to C₉ (2 072 → 34 242) and by about 16.2 from C₉ to C₁₁ (34 242 → 555 720), so C₁₃ should have of the order of 9 × 10⁶ rules [extrapolation, not measured].
  - Bernstein needs 3¹³ ≈ 1.6 · 10⁶ coefficients per class (9 times C₁₁'s) and an index of 4¹³ ≈ 6.7 · 10⁷ split pairs (about 16 times C₁₁'s 0.9 GB), so even the sped-up bern_fast.py of §8 (four int64 index arrays of 4¹³ entries) would need several GB per process.
  - What would make it feasible: the in-job Bernstein check of §6 (C̄₉) with canonical frontier nodes only, and a split-pair index streamed by e instead of stored. The odd-cycle reduction (../oddcycle/NOTES.md, t-581992d587) is the route to all odd holes; §8 is its base case k = 5.
- **Larger odd wheels** (C₇ plus a hub, facet x(rim) + 3x_h ≤ 3), the Petersen graph, line graphs and claw-free graphs: not attempted. (Line graphs: see ../linegraph/NOTES.md, t-9a1d836712.)
- **A paper proof.** In every case checked so far (C₅, C₇, W, C̄₇) most rules need no bisection, and on C₇ and C̄₇ none does: all Bernstein coefficients on the whole box are already ≥ 0 (counts in the logs). By the split-average identity of ../cmax/NOTES.md §2, a coefficient is an average over splits (X, X′) of k − |K∩R| (weighted for W). A combinatorial proof that these split averages are ≥ 0 for every rule would prove the inequality on paper, but some rules do need bisection, so the averages alone can be negative and a proof must use more than one multi-index at a time.
- **The general (C_max)** and κ < 2/3 are untouched.

## 7. The 9-cycle C₉ (t-999d5a5e8d)

Vertices 0..8, with i ~ j iff j − i ≡ ±1 (mod 9). α(C₉) = 4 and C₉ is t-perfect. `./run_c9.sh` runs every stage below and writes `logs/*_C9*.log`, each ending with its command line, exit code and wall time. Times are at load 12–37 on a shared 4-core host with 3 workers.

**Lemma 7a [exact computation].** STAB(C₉) = {x ≥ 0 : x_i + x_{i+1} ≤ 1 for the 9 edges, x(V) ≤ 4}.
`stab_check.py C9` (logs/stab_C9.log, 62 s) solves every choice of 9 of the 19 constraints in Fractions (92 378 = C(19, 9) systems) and finds 76 vertices, exactly the 76 stable sets (the Lucas number L₉).

**Lemma 7b [exact computation].** On C₉, for every π ∈ [0,1]⁹ and every generic maximum-a-weight rule, Σ_v ρ_vγ_v² ≤ 4.
- `enum_fast.py C9` (logs/enum_C9.log): 436 branching subsets, **34 242 rules, 1 903 up to the 18 dihedral symmetries**. One class has an orbit of 6 rules (it is fixed by the rotations by 3) and the other 1 902 have 18: 6 + 18 × 1 902 = 34 242 (counted by the sampler below). The sampling estimate in the task (`sample_count.py C9 60000`: Chao1 2.0 × 10⁴) was again low, by a factor of about 1.7.
  - 926 jobs (split depth 18), 4.48 million DFS nodes in the jobs. 4.44 million children were decided by a sample point and 31 189 by an LP point (each rounded and checked exactly).
  - 15 800 294 pruned branches in the jobs, each with an exact certificate: 15 797 198 with 2 rows, 2 382 with 3 rows, 714 by an LP Farkas certificate. The frontier above the jobs adds 5 838 two-row and 2 LP certificates.
  - Time: 2 218 s in all. The committed log is from a resumed run: a first run finished 334 of the 926 jobs and was stopped, and the logged run did the other 592 (263 s). About 32 min went to the single-threaded exact re-check of the 34 242 leaves and the symmetry reduction. The jobs took about 24 CPU-minutes in total.
  - The output is the sorted list of orbit minima, so it depends only on the set of rules: a clean rerun gives the same bytes. `logs/rules_C9.json` has 4 463 400 bytes, sha256 9fa3239c11e4a757e1dbfdf520c3c0f49e208784685fe6c2b1d0eb0f8163d26f.
- `bern_fast.py C9 --crosscheck` (logs/bfast_C9.log, 497 s): **ALL VERIFIED**. All 1 903 classes need **no bisection**: every Bernstein coefficient on the whole box [0,1]⁹ is ≥ 0, as on C₇ and C̄₇ (on W, 34 of 207 classes needed bisection). Self-tests on every 50th class: the coefficients equal those of bern_check_g.py's construction.
- Negative control with 39/10 in place of 4: every one of the 1 903 classes fails at a box corner, rc = 1, 556 s (logs/bfast_C9_neg.log). The bound 4 is attained by every maximal rule (f(X) a maximal independent subset of X, so f(S) = S for independent S; in particular by every enumerated rule): at the corner π = 1_S for an independent 4-set S (for example {0, 2, 4, 6}), γ_v = [v ∈ f(S)] = 1 and ρ_v = 1 for v ∈ S, and ρ_v = 0 off S, so Σ_v ρ_vγ_v² = |f(S)| = 4. A rule that is not maximal need not attain it (f ≡ ∅ gives 0 there); the upper bound is unaffected. (Scope corrected in t-f349ff0cff after cx-brisk-tern's review; this sentence first said "every rule".)
- The symmetry reduction is valid because the box and the rank inequality are invariant under the dihedral group.

**Independent check of the list [exact computation, plus sampling].** `c9_sample_check.py` shares no code with graphs.py, enum_fast.py, bern_fast.py or sample_count.py; it builds C₉ from scratch.
- Exact part: every listed rule picks a maximal independent subset of every X ⊆ V, is the minimum of its orbit, and no two listed classes share an orbit. The orbits are expanded: one orbit of size 6, 1 902 of size 18, 34 242 rules in all.
- Sampling part (logs/sample_C9.log, 81 s): seed 2, three distributions unlike enum_fast.py's (uniform on [1, 2²⁴), log-uniform up to 2²⁴, and 2²⁰ ± 2¹²), ties detected in exact int64 arithmetic. 600 000 generic a were kept of 607 173 drawn. They hit 27 687 distinct rules in 1 898 of the 1 903 classes, and **every sampled rule is in the list**.
- Negative control (logs/sample_C9_neg.log): the class of the first kept sample is dropped from the list, and the run must report sampled rules MISSING and exit 1. It did: class 1222 dropped, 24 of 60 000 samples missing, rc = 1.
- Sampling cannot prove completeness; the enumeration's exact certificates do. The sampler checks the list against a second implementation.

**Theorem C9 [Lemmas 1a, 7a, 7b; Lemma 1d of ../cmax/NOTES.md].** For every π ∈ [0,1]⁹ and every rule on C₉ (randomized included, so every maximum rule), (ρ_vγ_v²)_v ∈ STAB(C₉). So (C) and (C_max) hold on C₉.
*Proof.* By Lemma 7a it suffices to check the 9 edge inequalities and the rank inequality.
- Edges: the clique case through Lemma 1a.
- Rank: Lemma 7b and Lemma 1d of ../cmax/NOTES.md (k = 4) on (0,1]⁹, and continuity on the boundary. ∎

**Consequences [proved from Theorem C9 and §4].** By Lemma S, x(U) ≤ 4 for every 9-set U whose G[U] has a Hamiltonian cycle (type (vi) of §4). So Corollary 4(a) now covers every h-perfect graph whose odd cycles all have length ≤ 9, in particular every h-perfect (hence every t-perfect) graph on at most 10 vertices, and C₉ joins the generators of 𝒢₂ in Corollary 4(b). The #530 constant is unchanged (§5): nothing shows that terminal graphs lie in this class.

## 8. The 11-cycle C₁₁ (t-f349ff0cff)

Vertices 0..10, with i ~ j iff j − i ≡ ±1 (mod 11). α(C₁₁) = 5. `./run_c11.sh` runs every stage below and writes `logs/*_C11*.log`, each ending with its command line, exit code and wall time. Times are at load 10–14 on a shared 4-core host with 3–4 workers.

**Lemma 8a [cited, classical].** STAB(C₁₁) = {x ≥ 0 : x_i + x_{i+1} ≤ 1 for the 11 edges, x(V) ≤ 5}. Odd cycles are t-perfect (they are series-parallel; Boulala–Uhry 1979), as cited for C₅ and C₇ in ../cmax/NOTES.md Lemma 2a. It was not recomputed: `stab_check.py C11` would solve C(23, 11) = 1 352 078 Fraction systems of size 11, about 15 times C₉'s 92 378 (62 s, Lemma 7a).

**Lemma CC (connected levels) [proved].** Let a > 0 be a weight vector on V(G), X ⊆ V, and X₁, …, X_m the vertex sets of the components of G[X]. There are no edges between different X_j, so the independent subsets of X are exactly the unions S₁ ∪ … ∪ S_m with S_j independent in G[X_j], and a(S) = Σ_j a(S_j). Hence the maximum-a-weight independent subsets of X are exactly the unions of maximum-a-weight independent subsets of the X_j, and the maximum on X is unique iff it is unique on every X_j. So:
- (i) a is generic (a unique maximum on every X ⊆ V) iff it has a unique maximum on every X with G[X] connected;
- (ii) the generic rule f_a is determined by its values on the connected X: f_a(X) = f_a(X₁) ∪ … ∪ f_a(X_m);
- (iii) a connected X with only one maximal independent subset needs no choice (for a > 0 a maximum-weight independent subset is maximal).

So enum_fast.py's DFS over the choices at every branching X (X with more than one maximal independent subset) can be run over the **connected** branching X only, with the same sample points and exact certificates: a leaf there is a choice vector with an exact integer witness a whose maximum at each connected branching X is strict and equals the choice, so a is generic by (i) and the leaf is the rule f_a by (ii); different leaves give different rules, and every generic rule f_a is reached because the pruned branches carry exact infeasibility certificates, as in enum_fast.py. ∎
On C_n the connected subsets are V and the arcs, and an arc is branching iff it has at least 2 vertices. So C₁₁ has 11 · 9 + 1 = **100 levels instead of 1 849** branching subsets (C₉: 64 instead of 436).

`enum_conn.py` is enum_fast.py with these levels; the DFS, sample points, certificates and job files are unchanged. Its merge rebuilds every leaf's full rule from the witness over all branching X (strict argmax in exact int64; it asserts that the maximum is unique at every X and agrees with the leaf's choices), runs in parallel, and writes the same output (the sorted orbit minima). Validation: on C₇, W and C₉ it reproduces enum_fast.py's lists byte for byte (`logs/rules_fast_C7.json`, `logs/rules_fast_W6.json`, and `logs/rules_C9.json` with the sha256 of §7), C₉ in 98 s with 4 workers (logs/conn_C9.log; 279 s in an earlier run with 3 workers) instead of 2 218 s.
Stock enum_fast.py does not run on C₁₁: descend() recurses once per level and 1 849 > Python's default limit of 1 000. With the limit raised (a local one-line change, not committed), a probe of 19 of its 3 710 jobs took 24 s each, about 25 worker-hours in all.

**Lemma 8b [exact computation].** On C₁₁, for every π ∈ [0,1]¹¹ and every generic maximum-a-weight rule, Σ_v ρ_vγ_v² ≤ 5.
- `enum_conn.py C11` (logs/enum_C11.log): **555 720 rules, 25 260 up to the 22 dihedral symmetries**, every orbit of size 22 (22 × 25 260 = 555 720; no rule is fixed by a nontrivial symmetry). The sampling estimate of §6 (`sample_count.py C11 60000`: Chao1 7.0 × 10⁴) was low by a factor of about 8.
  - 16 236 jobs (split depth 22), 20.1 million DFS nodes in the jobs. 19.26 million children were decided by a sample point and 833 346 by an LP point (each rounded and checked exactly).
  - 198 166 204 pruned branches in the jobs, each with an exact certificate: 198 126 824 with 2 rows, 30 218 with 3 rows, 9 162 by an LP Farkas certificate. The frontier above the jobs adds 56 330 two-row and 2 LP certificates.
  - Time: the jobs ran in two resumed runs. Run 1 (3 workers, logs/enum_C11_part1.log) was stopped by its 42-minute cap after 5 309 jobs. Run 2 (4 workers, logs/enum_C11_part2.log) did the other 10 927 jobs in 2 299 s and merged in 125 s. That is about 80 minutes of wall time and 4.7 worker-hours, against about 25 worker-hours estimated for enum_fast.py. The committed logs/enum_C11.log is `run_c11.sh`'s rerun: it skips the 16 236 finished jobs, after checking that the frontier is unchanged, and redoes the merge (201 s).
  - `logs/rules_C11.json.gz` (gzip -n): 2 853 912 bytes; the uncompressed list has 267 696 684 bytes, sha256 3d13961838a6f3418b72eadda0717bbf7ae93f3fb00929352061c8508d61690d. The first merge and the rerun gave the same bytes.
- `bern_fast.py C11` in 32 chunks of about 790 classes, at most 6 at once (logs/bfast_C11_{0..31}.log; the stage is resumable: a chunk that passes leaves a stamp in the jobs directory with the sha256 of its chunk file and of the checker, bern_fast.py and graphs.py, and a rerun keeps a chunk only if that stamp matches and its log has rc 0 and ALL VERIFIED, so a fresh jobs directory reruns all 32 chunks; until cx-brisk-tern's review the script trusted the two log lines alone): **ALL VERIFIED: all 25 260 classes need no bisection** (every Bernstein coefficient on the whole box [0,1]¹¹ is ≥ 0, as on C₇ and C₉; each chunk's histogram is {1: 789} or {1: 790}). 108–454 s of wall time per chunk at load 12–19, about 40 minutes in all. Self-tests on every 50th class of each chunk (Bernstein evaluation against a direct rational evaluation at two random rational π, and the coefficients against the original construction, below). The tensor-product cross-check against bern_check_g.py's construction costs about 95 s per class on C₁₁, so it was run on 6 classes spread over the list (logs/bfast_C11_cross_{0..5}.log): all rc 0, 433–447 s each.
  - *Speed-up of bern_fast.py for C₁₁ (t-f349ff0cff).* As committed for C₉, bern_fast.py needed 0.8–1.3 s of CPU per C₁₁ class, plus 2 × 15.7 s for the term-by-term Bernstein evaluations of each 50th class's self-test and 22 s for the index: about 10 CPU-hours in all (measured at load ~15 on 4 cores). Three changes, none of which changes a verdict or an output line:
    1. The (e, split) index is built vectorized: each variable splits every pair into its children e_u = 0, 1, 1, 2, then a stable sort by e restores the plain loop's order. It takes 0.4 s instead of 22 s, and under `--crosscheck` it is asserted equal to the plain loop.
    2. The coefficients of all v come at once: H[Y] has bit v = [v ∈ f(Y + v)], and the weighted count is a table lookup on H[X] & H[X′] & (the mask of e_v ≥ 1). This takes 0.04–0.09 s per class. Every 50th class asserts equality with the original one-variable-at-a-time construction (`coeffs_ref`).
    3. The self-test's Bernstein evaluation contracts one axis at a time. Under `--crosscheck` it is asserted equal to the term-by-term sum.
  - Regression: with the new code, `bern_fast.py C9 logs/rules_C9.json` (logs/bfast_C9_fast.log, 41 s) prints the same lines as logs/bfast_C9.log apart from the cross-check wording. run_c11.sh's checks group reruns it and compares the lines. The 6 C₁₁ `--crosscheck` runs above exercise all three cross-checks.
- Negative control with 49/10 in place of 5 on every 40th class: rc 1, NOT ALL VERIFIED: all 632 classes have a negative Bernstein coefficient at a corner of the box ("corner violation"), as expected (logs/bfast_C11_neg.log, 805 s). The bound 5 is attained at π = 1_S for an independent 5-set S by every maximal rule, in particular by every enumerated rule, as in §7 (Σ_v ρ_vγ_v² = |f(S)| = 5 there). A rule that is not maximal need not attain it (f ≡ ∅ gives 0); the upper bound is unaffected.

**Independent check of the list [exact computation, plus sampling].** Two samplers, neither sharing code with graphs.py, enum_fast.py, enum_conn.py, bern_fast.py or sample_count.py, nor with each other.

*Standard library only.* `cycle_sample_std.py` runs under `python3 -I -S` (no numpy, no site-packages, no local imports). By Lemma CC a generic rule is fixed by its values on the 111 connected subsets of C₁₁ (the 110 arcs and V), so it keys rules by those values. First it checks, for every listed class and every X, that f(X) is the union of f over the components of C₁₁[X]; then two listed rules, or a listed rule and a sampled f_a, are equal iff their keys are equal. It expands the orbits on keys (pairwise disjoint). Then, for each random integer weight vector a ≥ 1 (seed 7; uniform on [1, 2²⁴), log-uniform up to 2²⁴, and 2²⁰ ± 2¹²), an exact path dynamic program along every arc gives each arc's optimum value, the number of optimal independent sets and an optimal set; V is split by v₀ out / v₀ in. a is kept iff every count is 1, and its key must be in the expanded list.
- logs/std_C11.log: 25 260 classes, every orbit of size 22, 555 720 rules; 200 000 generic samples kept of 202 968 drawn, **missing 0**: ALL SAMPLED RULES IN THE LIST (66 128 distinct rules in 13 449 classes). rc 0, 31 s.
- logs/std_C11_neg.log: with the first sampled class dropped, 20 000 samples report MISSING 8, rc 1, as expected.
- Controls: logs/std_C9.log (1 903 classes, 34 242 rules, 100 000 samples, missing 0), logs/std_C9_neg.log (MISSING 850, rc 1), logs/std_C7.log (148 classes, 2 072 rules, 100 000 samples hit 2 054 rules in all 148 classes, missing 0).

*With numpy.* `cycle_sample_check.py --n 11` is c9_sample_check.py for any odd cycle (same seed, distributions and checks; orbit images are keyed by a 16-byte BLAKE2b digest to fit in memory). With `--n 9` it reproduces logs/sample_C9.log and logs/sample_C9_neg.log line for line. It shares no code with graphs.py, enum_fast.py, enum_conn.py, bern_fast.py or sample_count.py.
- Exact part: the list has 25 260 classes, every orbit of size 22, 555 720 rules (logs/indep_C11.log, first lines).
- Sampling part (logs/indep_C11.log): 200 000 generic samples kept of 203 134 drawn, **missing 0**: ALL SAMPLED RULES IN THE LIST. They hit 66 308 distinct rules in 13 454 of the 25 260 classes. rc 0, 497 s.
- Negative control (logs/indep_C11_neg.log): with the first sampled class dropped from the list, 20 000 samples report MISSING 1, rc 1, as expected.

**Theorem C11 [Lemmas 1a, 8a, 8b; Lemma 1d of ../cmax/NOTES.md].** For every π ∈ [0,1]¹¹ and every rule on C₁₁ (randomized included, so every maximum rule), (ρ_vγ_v²)_v ∈ STAB(C₁₁). So (C) and (C_max) hold on C₁₁. The proof is that of Theorem C9 with k = 5. ∎

**Consequences [proved from Theorem C11 and §4].** By Lemma S, x(U) ≤ 5 for every 11-set U whose G[U] has a Hamiltonian cycle (type (vii) of §4). So Corollary 4(a) now covers every h-perfect graph whose odd cycles all have length ≤ 11, in particular every h-perfect (hence every t-perfect) graph on at most 12 vertices, and C₁₁ joins the generators of 𝒢₂ in Corollary 4(b). For the odd-cycle reduction of ../oddcycle/NOTES.md (t-581992d587), C₁₁ is now settled for every rule, not only outside case (Ω). The #530 constant is unchanged (§5).
