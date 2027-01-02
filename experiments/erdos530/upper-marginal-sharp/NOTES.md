# Lemma 1 at the clique constant q/(2−q) for maximum rules: partial results

Task t-fa0d1ade0c, parts (ii) and (iii). Part (i), the greedy case, is [greedy/NOTES.md](greedy/NOTES.md) (t-0c5372412e, cc-amber-ibis).

**Status.** The main question is **still open**: no proof and no counterexample.
It asks for Σ_v w_v p_v² ≤ (q/(2−q))·α_w(G) for the rule that Lemma 2 of [upper-push](../upper-push/NOTES.md) uses, a maximum independent set of G_q.
This file records what is settled around it: one no-go theorem, two exact reductions, the tight clique induction, the conditional limit and the factor-2 question of part (iii).
The acceptance criteria were amended to partial results by the task's creator (thread entry 38562). The open core is stated exactly in §9.

Labels:
- **[proved]**: a paper proof is in this file.
- **[exact computation]**: exhaustive enumeration, rational arithmetic or SAT.
- **[numerical]**: floating-point search. Evidence, not proof.

Scripts are in [maxrule/](maxrule/). `maxrule/run_all.sh` reruns all of them in a few minutes and writes `maxrule/logs/*.log`.
It needs python3 with numpy and scipy, and `cadical` on PATH (it ships with the Lean toolchain). The helper modules are climb_obstr_graphs.py (named graphs) and induct_test_lib.py.
**Reproducibility and tolerance.** Every script uses a fixed seed, and each log ends with its command line and exit code.
- Exact-computation outputs (SAT verdicts, counts, Fractions, K∩R independence) must match exactly.
- Floating-point outputs (LP values, s*, ratios) match the logs exactly on the versions below, with fixed seeds, and to ±1e-4 otherwise.
  On other numpy/scipy versions a hill-climb can take a different path. Then the claims to check are the stated bounds: no LP value above 1 + 1e-9 in §4, no dual failure in §5, and s* ≥ 0.82 in §6. The digits may differ.
- The logs here were produced with Python 3.12.3, numpy 1.26.4, scipy 1.11.4 and CaDiCaL from Lean v4.33.1.

## 0. Notation

- G is a finite graph and w ≥ 0. Each vertex v is retained independently with probability π_v. The homogeneous case π ≡ q is the one Lemma 1 needs, but see §3.
- X is the retained set, and a *rule* f picks an independent f(X) ⊆ X. A *maximum rule* has |f(X)| = α(G[X]), with any tie-break, possibly depending on X.
- γ_v = P(v ∈ f(X₋ᵥ ∪ v)), so p_v = P(v ∈ f(X)) = π_v γ_v. Also ρ_v = π_v(2−π_v) and c_v = π_v/(2−π_v) = π_v²/ρ_v.
- **Clique value for f** means Σ_v w_v p_v²/c_v ≤ α_w(G) for every w ≥ 0. That is, (ρ_v γ_v²)_v ∈ STAB(G), by LP duality since STAB(G) is down-closed. At π ≡ q this is Lemma 1 with constant q/(2−q).
- K_n with a priority rule attains it in the limit, so q/(2−q) is the best possible constant.

## 1. Two-copy proof and edge consistency [proved]

Take X and X′ independent. Let K = {v : v ∈ f(X₋ᵥ∪v) and v ∈ f(X′₋ᵥ∪v)} and R = X ∪ X′.
Then P(v ∈ K∩R) = ρ_v γ_v². If K∩R is always independent, the clique value follows.

Call f **edge-consistent** if no edge uv and sets X, X′ give all four of: u ∈ f(X), v ∈ f(X∪v), v ∈ f(X′) and u ∈ f(X′∪u).
- Every edge of G[K∩R] joins A = K∩(X∖X′) to B = K∩(X′∖X), because K∩X ⊆ f(X).
- Such an edge is exactly a violation of edge consistency.
- So **every edge-consistent rule has the clique value.**

Greedy rules are edge-consistent; this is the theorem of greedy/NOTES.md. [maxrule/greedy_check.py](maxrule/greedy_check.py) **[exact computation]** checks K∩R independent for all pairs (X, X′) on all labeled graphs with n ≤ 4 under all orders, on every labeled 5-vertex graph under 3 orders and on 60 random graphs with n = 6–7 (log: maxrule/logs/greedy_check.log). Its part C shows that maximum-weight rules violate it.

## 2. No-go: maximum rules are not edge-consistent on even holes

**Theorem [proved].** No maximum rule on C₄ is edge-consistent. The property is hereditary (restrict f to subsets of V′), so no graph with an induced C₄ has an edge-consistent maximum rule.

*Proof.* Label C₄ as 0–1–3–2–0. Its maximum sets are {0,3} and {1,2}. Say "b displaces a" if some X with a ∈ X, b ∉ X has a ∈ f(X) and b ∈ f(X+b). Edge consistency says each edge is displaced in at most one direction.
- By symmetry, f({0,1}) = {0}. So 0 displaces 1 (take X = {1}), and 1 must never displace 0.
- f({0,2,3}) = {0,3}, its only maximum set. So f(V) = {0,3}: otherwise f(V) = {1,2}, and 1 displaces 0 from X = {0,2,3}.
- f({0,1,2}) = {1,2}, its only maximum set. Together with f(V) = {0,3}, this shows that 3 displaces both 1 and 2.
- So 2 never displaces 3. f({1,2,3}) = {1,2}, its only maximum set. So f({1,3}) = {1}: otherwise 3 ∈ f({1,3}) and 2 displaces 3.
- But f({3}) = {3} and f({1,3}) = {1}, so 1 displaces 3, a contradiction. ∎

**SAT census [exact computation]** ([maxrule/ec_sat.py](maxrule/ec_sat.py), [ec_c4free.py](maxrule/ec_c4free.py), [ec_cycles.py](maxrule/ec_cycles.py), CaDiCaL). The encoding is a one-hot maximum set per X plus one orientation per edge.
- n ≤ 5: of all connected graphs, the unsatisfiable ones are C₄ and the five 5-vertex graphs with an induced C₄.
- n = 6: of the 63 connected graphs without an induced C₄, only C₆ is unsatisfiable.
- C₃, C₅, C₇ and C₉ are satisfiable; C₄, C₆ and C₈ are not. 60 random connected even-hole-free graphs on 7 vertices are all satisfiable.
- Connected graphs suffice: on a disjoint union, the union of edge-consistent maximum rules of the components is one.
- So for n ≤ 6: **an edge-consistent maximum rule exists iff G has no even hole.** For larger n this is a conjecture.

**Consequence: mixtures lose Θ(k) [proved].** The two-copy proof of §1 cannot reach maximum rules in general, and mixing edge-consistent rules does not repair it.
Let G be k disjoint copies C⁽¹⁾,…,C⁽ᵏ⁾ of C₄, with retention q ∈ (0,1). Put
c(q) = min over edge-consistent deterministic rules g on C₄ of (Eα(C₄,q) − E|g(X)|).
- The minimum is over finitely many rules, and each term is > 0. An edge-consistent g is not maximum by the theorem, so |g(X)| < α(X) for some X, and every X has positive probability. Hence c(q) > 0.
- Let f be an edge-consistent rule on G. Fix the retained set Y outside copy j. Then g(X_j) := f(X_j ∪ Y) ∩ C⁽ʲ⁾ is a rule on C⁽ʲ⁾.
  It is edge-consistent: every edge of G lies inside one copy, so a violation for g with sets X_j, X′_j is a violation for f with X_j ∪ Y, X′_j ∪ Y.
- Hence E|f(X) ∩ C⁽ʲ⁾| ≤ Eα(C₄,q) − c(q) for every j. Summing over j gives E|f| ≤ Eα(G_q) − c(q)·k.
- This is linear in f, so it holds for every mixture of edge-consistent rules.
- Lemma 2 needs Σp = Eα(G_q), and any such mixture falls short of it by Θ(k).
Bipartite and other perfect graphs still have the clique value for every rule, via the fractional clique-cover corollary of greedy/NOTES.md. **The obstruction is to the method, not to the statement.**

## 3. Blow-up identity: heterogeneous retention is free [proved; checked by exact computation]

Replace each vertex i of H by an ordered clique of n_i vertices of weight w_i, and join cliques i and k completely when ik ∈ E(H). Call the result G.
- Run any rule F on the set O of occupied cliques, then take the first present vertex of each chosen clique. This is a rule on G, and it is a maximum rule if F is, since α(G[X]) = α(H[O]).
- With π_i = 1 − (1−q)^{n_i} and g_i = P(i ∈ F(O) | i ∈ O), we get p_{(i,j)} = q(1−q)^{j−1} g_i. Summing the geometric series gives, exactly and for every q,
  **Σ_v w_v p_v² = (q/(2−q)) · Σ_i w_i ρ_i g_i²** with ρ_i = π_i(2−π_i), and α_w(G) = α_w(H).
- So the clique value for this rule on G is the same as the clique value on H at the heterogeneous retention π.
- As q → 0 with n_i ≈ t_i/q, the π_i fill (0,1). Hence the homogeneous statement at small q, the case the limit uses, implies the statement for every heterogeneous π. A heterogeneous counterexample on a small H would give a homogeneous counterexample on a blow-up.

[maxrule/blowup_check.py](maxrule/blowup_check.py) **[exact computation]** enumerates X on the blow-up in Fractions. It covers C₅ with sizes (2,2,2,1,1), C₄ with (2,3,1,2) and P₃ with (3,3,3), at q = 1/3 and 1/2 with random maximum rules F and integer weights. Both sides agree in all 12 cases.

## 4. Searches over maximum rules: no violation [numerical]

The test quantity is the LP value max{Σ w ρ γ² : w ≥ 0, w(I) ≤ 1 for every maximal independent I}. The clique value holds iff it is ≤ 1.
- [maxrule_lp.py](maxrule/maxrule_lp.py) covers all connected graphs with n ≤ 5, random heterogeneous π, lexicographic and random tie-breaks. Worst value 1.000000; it approaches 1 only as some π_v → 1.
- [climb_obstr.py](maxrule/climb_obstr.py) hill-climbs over **all** maximum rules (any maximum set per X) on C₄, C₆, C₅ and the five 5-vertex obstructions, with 12 π starts × 300 steps each. Best values 0.9938–0.99975.
- [climb_rand.py](maxrule/climb_rand.py): 25 random connected graphs on 6 vertices (best 0.99997) and 8 on 7 vertices (best 0.99298).
- [climb_special.py](maxrule/climb_special.py): W₅, the prism, C₅ and C₄ sharing an edge, C₇ plus a chord, C̄₇ and Petersen. All best values are below 1 (largest 0.99311).
- [stab_lp.py](maxrule/stab_lp.py) uses homogeneous q and maximum-weight rules on random n ≤ 6. The worst values are 0.46 (q = 0.05), 0.93 (0.2), 0.9998 (0.5) and 1.000000 (0.8). This agrees with upper-push/REDTEAM.md.

Exact values are in maxrule/logs/. **No violation was found.** The founder's independent all-rules search (thread entry 38543: all 120 MWIS rules on C₅, sampled rules on C₇, best-response climbs on co-C₇, Petersen and random graphs on 7–8 vertices) also found none. There the maximum approaches 1 only at the corner π → 1.

## 5. Dual form and the tight clique induction [proved]

Fix π and let P* be the closed convex hull of the marginal vectors p of all rules.
- P* is down-closed, and its support function on a ≥ 0 is h(a) = E α_a(G_π), attained by the maximum-a rule.
- The allowed set T = {p ≥ 0 : (p_v²/c_v) ∈ STAB(G)} is convex and down-closed. Convexity holds because ((p+p′)/2)² ≤ (p²+p′²)/2 and STAB is convex and down-closed.
- Two such sets satisfy P* ⊆ T iff their support functions compare. Hence:

**The clique value for every rule ⟺ for every a ≥ 0, E α_a(G_π) ≤ Ψ(a) := max_{x∈STAB(G)} Σ_v a_v √(c_v x_v).**

This also shows that only maximum-weight rules matter. For π ≡ q it is equivalent to (E α_a(G_q))² ≤ (q/(2−q))·α_w(G)·Σ a_v²/w_v for all a, w > 0.

*Maximum rules only.* Let α_a^max(H) be the largest a-weight of a maximum-cardinality independent set of H. The marginal hull P*_max of maximum rules is not down-closed. But T is, so P*_max ⊆ T iff the support functions compare on a ≥ 0, and h_{P*_max}(a) = E α_a^max(G_π). Hence
**every maximum rule has the clique value ⟺ for every a ≥ 0, E α_a^max(G_π) ≤ Ψ(a).**

*Cliques, by induction (tight).* For a clique, Ψ(a) = √(Σ a_v² c_v) by Cauchy–Schwarz.
- Remove the heaviest vertex v. Let Y = E α_a((K−v)_π) ≤ a_v and y = Y/a_v.
- Then E α_a(K_π) = (1−π_v)Y + π_v a_v, and the step needs (1−π)Y + πa ≤ √(a²c + Y²).
- That is equivalent to π/(2−π) − π² + ρy² − 2π(1−π)y ≥ 0. The minimum over y, at y = (1−π)/(2−π), is exactly 0.
- So the clique case has no slack.

Negative findings for the general step [numerical]:
- *Greedy two-copy points don't suffice.* Each order σ gives ρ γ_σ² ∈ STAB, and mixtures certify Σ a π (E_λ γ_σ²)^{1/2}.
  On C₄ ([l2greedy.py](maxrule/l2greedy.py), Frank–Wolfe over all 24 orders), the best mixture stays up to 0.37% below E α_a for some (π, a) (log: E α_a / best = 1.0037). A proof has to produce STAB points that no greedy coupling produces, such as the clique-cover points.
- *The naive vertex induction fails.* Take x′ optimal for G−v and mix it with e_v + x′|_{V∖N[v]}. The step then fails on random connected graphs with n ≤ 6: at the heaviest v in 11 of 16 graphs ([induct_test.py](maxrule/induct_test.py)), and at every v in 5 of 30 ([induct_any.py](maxrule/induct_any.py)). The dual target itself never failed.

## 6. Repairing K∩R for maximum rules [numerical lead]

A maximum rule has conflict edges A–B inside K∩R (§1). Two repairs were tried.

- **Local patches**: keep A, drop the B-vertices next to A, add back free vertices of f(X), and average with the mirror. For some vertex these fall short of ρ_vγ_v² by up to 0.0033 in probability (8 of 39 random maximum rules) ([patch_test.py](maxrule/patch_test.py), [patch_order.py](maxrule/patch_order.py)).
  The crude J = f(X) ∪ (B ∖ N(f(X))) already fails for greedy on a clique, so a repair must keep K∩R wherever it is independent.
- **Random side per conflict component** ([conf_repair.py](maxrule/conf_repair.py), [conf_climb.py](maxrule/conf_climb.py)):
  - J_conf is K∩R with one side (A or B) deleted in each connected component of the conflict graph, chosen by a fair coin. It is independent: C = K∩X∩X′ has no neighbour in A ∪ B, and every edge of G[K∩R] is a conflict edge.
  - Use J = f(X) with probability λ and J_conf otherwise. Let s* = max_λ min_v P(v ∈ J)/(ρ_vγ_v²), with λ on a grid of 201 points, so each s* is attained. P(v ∈ J) is computed exactly by enumerating all pairs (X, X′).
  - P(v ∈ J) ≥ s·ρ_vγ_v² for all v puts s·ργ² in STAB, which is Lemma 1 with constant q/(s(2−q)) at π ≡ q. So s* ≥ 1 is the clique value, and **a uniform s* > 3/4 gives lim c(q)/q = 1/(2s*) < 2/3, which beats d(q).**
  - Adversarial hill-climbs over all maximum rules and over π, minimizing s*, found s* values of 0.826–0.936 (logs/conf_climb_{a,b,c,K}.log). The lowest was 0.826, on C₆ with a chord. The graphs were C₄, C₅, C₆, C₇, K₂₃, K₂₄, K₃₃, K₃₄, the prism, C₆ with a chord, C₅ and C₄ sharing an edge, the five 5-vertex obstructions and K₃–K₆. Random maximum rules give 0.88–0.94 (logs/conf_repair.log). A local search only gives an upper bound on the true minimum over rules.
  - *Complete bipartite graphs, exactly* (t-0de1ad60df, [maxrule/conf_bipartite.md](maxrule/conf_bipartite.md)). On K_{a,b} with π ≡ q, the rule takes the larger retained side, with ties to a fixed side. There γ_v and P(v ∈ J_conf) reduce to sums over binomial counts [proved]. The script matches pconf/gammas on all K_{a,b} with a + b ≤ 8 and matches a Fraction brute force for a + b ≤ 6.
    In the tables (q = 1/2 … 1/100) the minimum of s* is not at a balanced K_{a,b} but at the star K_{1,b} with ties to the centre and bq ≈ 1.0–1.37 (1.0 at q = 1/2, 1.37 at q = 1/100): 25/27 at q = 1/2, 13/15 at q = 1/5, and 0.8342 at q = 1/100 [values exact; that they are the grid minima is a float search for q < 1/2]. This is scoped to those tables: at q = 3/4, K_{2,2} (79744/80905) is below every star (61888/62575) [exact, brute-checked].
    In the Poisson limit q ↓ 0 the star value tends to 0.8324517…, the value at the root of e^λ(1+λ) = λ² + 4λ + 2 [closed form proved]. That is an upper bound on the infimum of s*; that it is the infimum is conjectural (a float grid over (λ_a, λ_b) ∈ [0, 8]²). The uniform lower bound s* ≥ 7/9 > 3/4 is cx-north-wren's paper proof (entry 40974, cited in conf_bipartite.md §5). So **complete bipartite graphs stay above 3/4**, and do not refute route 1.
  - *Small graphs, every maximum-a rule, exactly* (t-7cf08db10c, [maxrule/conf_small.md](maxrule/conf_small.md)). At π ≡ q ∈ {1/2, 1/5, 1/10}, on all connected graphs with n ≤ 5 and on C₆, the domino (C₆ with an antipodal chord), the prism and K₃,₃, all 4 945 generic maximum-a rules have s* ≥ 11/12 [exact computation; λ optimized exactly]. The minima are 199/216 (domino, q = 1/2) and 11/12 (K_{1,4}, q = 1/5). At the hill-climbs' π, maximum-a rules stay ≥ 0.85356 on the domino, so the 0.826 record needs a rule outside that class [numerical comparison].
  - *Why this is not yet a proof.* The loss at v is half the probability that v ∈ K∩R lies in a conflict.
    [proved] That loss is at most π_v(1−π_v)·E N′_v(Z), with Z distributed as X₋ᵥ. Here N′_v(Z) counts the *pivotal displacers*: b ∈ N(v)∩Z with b ∈ f(Z+v) and v ∈ f(Z−b+v).
    For v ∈ A, a conflict needs some b ∈ N(v)∩(X′∖X) with b ∈ f(X+b). Drop the other conditions on X′, which leaves P(b ∈ X′) = π_b. Then substitute Z = X₋ᵥ + b; the measure changes by π_b/(1−π_b). The case v ∈ B is the mirror.
    On cliques N′_v ≤ 1. On K_{k,k−1} it is unbounded. Take parts {b₁…b_k} and {v, c₁…c_{k−2}} and Z = all vertices but v. With ties broken toward the side containing v, every b_i is pivotal, so N′_v = k. So a uniform bound needs more than counting pivotal neighbours.

## 7. Part (iii): conditional limit and the factor 2 of Lemma 2 [proved]

Suppose Lemma 1 holds for the maximum rule with constant c(q) in place of d(q). The upper-push chain is otherwise unchanged: Lemma 2 uses Lemma 1 for that one rule, with endpoint weights and with unit weights.
Then E α(G_q)/m ≤ √c(q), and the coefficient is √(c(q)/q).
- At c = q/(2−q) this is 1/√(2−q), which decreases to **1/√2 ≈ 0.70711** as q → 0. The bound from Lemma 1 as proved is √((2+q³)/3) → √(2/3).
- More generally, any c with lim c(q)/q = κ < 2/3 gives √κ.

The factor 2 in Lemma 2 is tight term by term:
- *Seed distances.* If A₀ ⊆ D(S) for an independent seed S, the internal pairs give w(S) ≥ 2|A₀|. The same 2 appears on the other side of the chain, as 2Σ_{A₀}R(d) ≤ Σ w s².
- *Cross distances.* The packing proof (upper-deletion-sharper §3, the paragraph that ends in the multiplicity bound) pairs each surviving incidence (x,a) with (g(a), g(x)) under the unique listed isometry g. A reflected copy U ⊇ S ∪ (c−S) realizes multiplicity exactly 2 at every distance |c−s₁−s₂| with s₁ ≠ s₂.
- So (6) cannot improve by sharper packing alone. A cross multiplicity of 1 would replace 2|A₀| by |A₀| + |D(S)| ≤ |A₀| + α(G)²/2, which brings back the dependence on x = α(G)/m that the chain avoids.

Whether the whole chain is tight is open. It would be tight for a terminal graph that is clique-like for Lemma 1 and Sidon-like for the window; with the clique constant, that would make 1/√2 the limit of this method.

The graph inequality remains of interest independently of #530. The random-sample theorem gives the stronger upper bound 0.63818 for the limsup by taking the retention probability to zero after the interval limit. See [He, Theorem 1.1 and §3, building on Yang, Theorem 1.3 and Lemma 4.7](../upper-flat-components/NOTES.md#7-context-and-scope).

## 8. Other negative results

- **Lemma C is false [proved by the exact formula below; found by a floating-point exhaustive search].** Lemma C is the threshold profile E α_w(H_q) ≤ α_w(H)(1 − (1−q)^{w(H)/α_w(H)}). Through the level-set argument it would give 1/2.
  - C₅ at q = 0.9 has ratio 1.00091 ([lemmaC.py](maxrule/lemmaC.py), exhaustive over n ≤ 6).
  - Exactly, with ε = 1−q: 2 − E α(C₅) = 2ε⁵ + 5qε⁴ + 5q²ε³. The terms are: nothing retained, one vertex, and two adjacent vertices; every other pattern has α = 2. So E α(C₅) ≈ 2 − 5ε³, against Lemma C's 2 − 2ε^{5/2}. Lemma C fails exactly when 2ε⁵ + 5qε⁴ + 5q²ε³ < 2ε^{5/2}. Bisection, with a 2·10⁵-point sign scan showing a single crossing, puts this at 0 < ε < 0.28834, that is q > 0.7117. Unit-weight C₅ at q = 0.9 has ratio 1.00091, as the search found.
  - The same formula with ε = e^{−λ} is the q → 0 limit for C₅ blown up with cliques of size λ/q. So Lemma C fails asymptotically too.
- **The graph-mean differential family can't beat 2/3 on its own [proved].** With F(t) = Σ w(p−qt)₊/α_w, the two-stage graph mean gives F(t) ≤ a² − (a+t−1)(−F′(t)) for every a ∈ [1−t, 1]. The profile F = (1−t)² saturates the whole family at a = 1−t, and it has 2∫F = 2/3.
- **Continuum model on C₅ [numerical]** ([c5.py](maxrule/c5.py), Monte Carlo): maximum-weight rules give J/α between 0.466 and 0.471, below the clique value 0.5. Greedy in time order gives (1/90 + 1/9 + 4/63)·5/2 = 0.4643.

## 9. The open core, exactly, and where a proof would have to go

Fix a finite graph G and π ∈ (0,1)^V, and put c_v = π_v/(2−π_v). With Ψ(a) = max_{x∈STAB(G)} Σ_v a_v √(c_v x_v) as in §5, the open statement is

  **(C_max)  E α_a^max(G_π) ≤ Ψ(a) for every a ≥ 0**, where α_a^max is the largest a-weight of a maximum-cardinality independent set.

- By §5, (C_max) for G and π ⟺ every maximum rule has the clique value Σ_v w_v p_v²/c_v ≤ α_w(G) for all w ≥ 0.
- At π ≡ q this is Lemma 1 with constant q/(2−q) for the rule Lemma 2 uses, and the upper-push chain then gives 1/√2 (§7). Only q → 0 matters for the limit.
- By §3, the homogeneous small-q case for all graphs already implies (C_max) at every heterogeneous π.
- For fixed G and π the all-rules version, E α_a(G_π) ≤ Ψ(a), is equivalent to the clique value for every independent-set rule. Universally over graphs, it follows from (C_max) even if the latter is assumed only on well-covered graphs. Adding a private clique at each vertex lets any rule on the original graph extend to a maximum rule with probability tending to one. [Private-clique reduction, §3](reduce/NOTES.md)
- Lemma 2 needs less than either: one maximum rule (ties broken by vertex order), and only the weights the chain uses.
- Status: the clique value for every rule, hence (C_max), is proved for cliques (§5) and for perfect graphs (clique covers, greedy/NOTES.md).
  If G has an edge-consistent maximum rule, *that* rule has the clique value (§1). That is all Lemma 2 needs on such G, but it does not prove (C_max) for G.
  (C_max) is open in general. All searches found it true (§4, and the founder's 38543), and the two-copy method provably cannot settle it (§2).
  Update (t-788385d4bd): [cmax/NOTES.md](cmax/NOTES.md) proves the clique value for every rule at every π on C₅ and C₇ (exact computation), hence on all clique-sums of perfect graphs, C₅ and C₇.
  Update (t-656776cb65): [antihole/NOTES.md](antihole/NOTES.md) proves the same for the 5-wheel (exact computation; the first case with a non-0/1 facet), adds a spanning-subgraph transfer, and so covers every h-perfect graph on at most 8 vertices and clique-sums with the 5-wheel. The #530 constant is unchanged.
  Update (t-35a3498a34): the same folder's §2 adds the 7-antihole C̄₇ (exact computation: a faster, resumable enumerator finds 123 060 generic maximum-weight rules, 8 790 up to symmetry, and every one passes the exact Bernstein check with no bisection). C̄₉ is out of reach of the enumeration (§6 there). The #530 constant is unchanged.
  Update (t-082a71beaf): [search/NOTES.md](search/NOTES.md) searches every connected graph on ≤ 8 vertices (all maximum rules, q on an 8-point grid) and finds **no counterexample** to (C_max) [computation: float branch and bound, near-1 values rechecked exactly; smallest margin 1.54e-7 at q = 9/10]. Measured cost of the same search: n = 9 ≈ 231 CPU-h, n = 10 ≈ 51 600 CPU-h. The #530 constant is unchanged.

Routes:

1. Charge conflict edges, since the pointwise method is dead (§2). Conflicts run only between K∩(X∖X′) and K∩(X′∖X). §6's numerical lead (s* ≥ 0.826 in every search, **unproved**) suggests a uniform s* > 3/4 may hold. Proving it would already beat √(2/3).
   On complete bipartite graphs at π ≡ q, with fixed-side ties, s* ≥ 7/9 at every q [cited: cx-north-wren 40974]; on the tabulated grids s* ≥ 0.8341 [numerical, minima rechecked exactly], and the conjectured infimum is the star limit 0.8324517… (an upper bound on the infimum; stars are the worst case in the tables, not at q = 3/4) [exact computation + numerical, [maxrule/conf_bipartite.md](maxrule/conf_bipartite.md)].
2. Alternatively, prove the dual inequality of §5 by an induction whose x′ is *not* optimal for G−v, or that combines clique-cover points (perfect parts) with greedy points (edge-consistent parts).
3. Any constant κ < 2/3 for small q improves the coefficient to √κ (§7).
