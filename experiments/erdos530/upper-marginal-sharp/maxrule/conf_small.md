# Random-side conflict repair on small graphs: exact s* for every generic maximum-a rule

Task t-7cf08db10c. This file computes the quantity s* of [../NOTES.md §6](../NOTES.md) (route 1 of §9) **exactly**, for **every** generic maximum-a rule, at π ≡ q ∈ {1/2, 1/5, 1/10}. It does this on all 31 connected graphs with n ≤ 5 and on the four n = 6 hill-climb graphs C₆, C₆ with a chord, the prism and K₃,₃. Before this, the only exact values were on K_{a,b} with fixed-side ties ([conf_bipartite.md](conf_bipartite.md)).

Labels:
- **[proved]**: the argument is in this file.
- **[exact computation]**: rational arithmetic (`fractions.Fraction`) and integer counts, compared for equality.
- **[numerical]**: double precision. Evidence, not proof.
- **[cited: file §]**.

Script: [conf_small.py](conf_small.py) (standard library). It imports the accepted [../search/near1.py](../search/near1.py) (exact cone feasibility, `rule_full`) and `to_graph6` from [../search/graphs.py](../search/graphs.py). The `crosscheck` and `climb` stages also import the accepted [conf_repair.py](conf_repair.py), [maxrule_lp.py](maxrule_lp.py) and [climb_obstr_graphs.py](climb_obstr_graphs.py), which need numpy and scipy.
To rerun: `./run_conf_small.sh` (2–5 minutes on one core, depending on load). It writes [logs/conf_small.log](logs/conf_small.log), which ends with `ALL STAGES PASSED` and `[rc=0 …]`. Under `python3 -O` the script refuses to run.

## Answer

- **[exact computation]** No rule has s* < 3/4. Over all 35 graphs, all 4 945 generic maximum-a rules (702 classes up to automorphisms) and the three values of q, the smallest s* values are:

  | q | min s* | graph | witness a | λ* |
  |---|---|---|---|---|
  | 1/2 | **199/216 ≈ 0.921296** | C₆ with the chord {0,3} (the domino, bipartite) | (10, 6, 3, 4, 1, 6) | 0 |
  | 1/5 | **11/12 ≈ 0.916667** | star K_{1,4}, ties to the centre | (4, 3, 1, 3, 1) | 0 |
  | 1/10 | **3103/3211 ≈ 0.966366** | star K_{1,4}, ties to the centre | (4, 3, 1, 3, 1) | 0 |

  On the 21 non-bipartite graphs the minimum is 296512/320427 ≈ 0.925365 at q = 1/2 (the prism, a = (6, 5, 2, 4, 2, 1), λ* = 33209/106809). At q = 1/5 it is 827/891 ≈ 0.928171, and at q = 1/10 it is 128471/132278 ≈ 0.971220, both on `D{_` (the cricket: K_{1,4} plus one edge between two leaves).
- So on these graphs the uniform route-1 repair is **not refuted** for maximum-a rules at these q. The closest approach to 3/4 has margin 11/12 − 3/4 = 1/6.
- **[exact computation]** At q = 1/2 two graphs go below every complete bipartite value. In conf_bipartite.md §2, the q = 1/2 minimum over K_{a,b} with a, b ≤ 16 and fixed-side ties is 25/27 ≈ 0.925926. The domino gives 199/216 and the prism gives 296512/320427, both smaller. Fourteen of the 35 graphs have minimum exactly 25/27 at q = 1/2 (the K_{1,2}-with-ties-to-the-centre value).
- At q = 1/5 and 1/10 the smallest value on these graphs is the largest star available (n ≤ 5 gives K_{1,4}), as in conf_bipartite's star family. Small graphs at small q retain few vertices, so their s* tends to 1. The n ≤ 6 minimum at q = 1/10 therefore says little about q → 0, where the stars K_{1,b} with bq ≈ 1.37 approach 0.83245… [cited: conf_bipartite.md §3].
- s* can exceed 1. On the 5-wheel at q = 1/2 the largest value is ≈ 1.066667.

**What this does not cover.** Only π ≡ q at three values of q, only n ≤ 5 plus four graphs with n = 6, and only maximum-a rules. Route 1 itself (a uniform s* > 3/4 over all graphs, all q and all maximum rules) remains **open**.

## 1. Definitions [cited: ../NOTES.md §6]

- Two independent retentions X, X′ with π ≡ q.
- K = {v : v ∈ f(X₋ᵥ+v) and v ∈ f(X′₋ᵥ+v)}, and R = X ∪ X′.
- J_conf is K∩R with one side deleted, by a fair coin, in every connected component of G[K∩R] that has at least 2 vertices. An isolated vertex of G[K∩R] always survives. Every edge of G[K∩R] is a conflict edge, so this is conf_repair.pconf's rule: weight 1 for a singleton component and 1/2 otherwise.
- J = f(X) with probability λ, and J_conf otherwise.
- γ_v = P(v ∈ f(X₋ᵥ+v)) and ρ = q(2 − q).
- **s* = max_{λ∈[0,1]} min_v P(v ∈ J)/(ργ_v²).**

A **generic maximum-a rule** takes a maximum-cardinality independent set of G[X], and breaks ties by the largest a-weight, where a has no ties among the maximum independent sets of any G[X].

## 2. Method

**(a) Exact polynomials [proved].**
- v ∈ f(X) iff v ∈ X and v ∈ f(X₋ᵥ+v). These events are independent, so P(v ∈ f(X)) = qγ_v.
- γ_v = Σ_k c_v(k) q^k (1−q)^{n−1−k}, where c_v(k) = #{Y ⊆ V − v : |Y| = k, v ∈ f(Y+v)}.
- P(v ∈ J_conf) = ½ Σ_k d_v(k) q^k (1−q)^{2n−k}. Here d_v(k) sums, over the pairs (X, X′) with |X| + |X′| = k, the value 2 if v is isolated in G[K∩R], 1 if v ∈ K∩R is not isolated, and 0 otherwise.

`count_polys` computes the integer counts once per rule. `probs` evaluates them in Fractions.
The `crosscheck` stage also recomputes γ and P(v ∈ J_conf) by a direct Fraction sum over all pairs (`probs_pi`), and asserts exact equality.

**(b) λ exactly [proved].**
- Each v gives an affine line L_v(λ) = A_v + λB_v, with A_v = P(v∈J_conf)/(ργ_v²) and B_v = (qγ_v − P(v∈J_conf))/(ργ_v²).
- γ_v ≥ (1−q)^{n−1} > 0, since f({v}) = {v}, so every line is defined.
- φ(λ) = min_v L_v(λ) is concave and piecewise linear. Its breakpoints are points where two lines with different slopes are both active, so they are crossings of two lines.
- A concave piecewise-linear function on [0, 1] attains its maximum at 0, at 1 or at a breakpoint, because on each linear piece it is maximized at an end of the piece.
- So s* = max of φ over {0, 1} ∪ {crossings of two lines in (0, 1)}. `sstar` evaluates every candidate exactly and reports λ* (the smallest maximizer) and the vertices tight there. There is no grid.

**(c) Every rule, exactly [proved + exact computation].**
- A generic maximum-a rule is determined by its choices at the *branching* subsets X, those where G[X] has at least two maximum independent sets. Elsewhere the maximum independent set is unique.
- Adding a constant to a changes nothing, because only sets of equal size are compared. So a > 0 is no loss.
- `enumerate_rules` runs a DFS over the branching subsets in order of size. It tries every maximum independent set S of G[X] and keeps the strict rows a(S) > a(T) for the other maximum T.
  - A branch is kept iff the system is feasible. This is decided by the accepted `near1.Cone`: a cycle in the pair relation is a telescoping Farkas certificate of infeasibility, a pooled integer witness is checked exactly, and otherwise an exact Fraction simplex decides.
  - So every realizable rule is found, and every leaf carries an integer witness a.
- **Asserted** for every leaf:
  - `near1.rule_full(adj, a)` (maximum cardinality, then largest a-weight; it raises on a tie) reproduces the leaf's rule on all 2ⁿ subsets;
  - every f(X) is a maximum independent set of G[X];
  - the leaves are distinct.

**(d) Symmetry [proved].** For an automorphism σ, the transported rule f^σ(X) = σ f(σ⁻¹X) has γ_{σv}(f^σ) = γ_v(f), and the same holds for P(·∈J_conf), because the law of (X, X′) is σ-invariant at π ≡ q. So s* is constant on classes. The table evaluates one representative per class, and the class sizes are asserted to add up to the rule count.

**(e) Graphs [exact computation].** All graphs on n ≤ 5 vertices are generated, the connected ones kept and reduced by a brute-force canonical form. The counts 1, 1, 2, 6, 21 are asserted (OEIS A001349). The n = 6 graphs use climb_obstr_graphs.OBS's labelling. Its "C6chord" has the chord {0, 3} between opposite vertices, so it is the bipartite domino (two C₄ sharing an edge).

## 3. Checks [exact computation unless stated]

Log lines 2–7:
- **crosscheck**: 132 rules on the 33 graphs with n ≥ 3, at q ∈ {1/2, 1/5, 3/10}.
  - [numerical] γ agrees with maxrule_lp.gammas to 8.9e-16, and P(v ∈ J_conf) agrees with conf_repair.pconf to 8.5e-15.
  - conf_repair.best_s's 201-point grid value never exceeds the exact s*. The largest gap is 1.03e-3.
  - [exact] The count polynomials equal the direct Fraction pair sum on all 132 rules.
- **bipartite**: the exact values of conf_bipartite.md are reproduced, each from the max-a rule given by its tie side's witness weights:
  - K_{1,2}, ties to the centre, q = 3/4: **61888/62575**;
  - K_{2,2}, ties to the a-side, q = 3/4: **79744/80905**;
  - K_{1,2} at q = 1/2: 25/27, and K_{1,6} at q = 1/5: 13/15 (the §2 star minima there).

## 4. Table [exact computation]

Columns:
- rules / classes: generic maximum-a rules, labelled and up to automorphisms;
- min s*, with the witness a of one minimizing class;
- max s* over the classes.

The exact fractions, λ*, the tight vertices and the number of minimizing classes are in the log. Unnamed graphs are given in graph6.

| graph (graph6) | n, m | bip. | rules / classes | q=1/2 min s* [witness a] | max | q=1/5 min s* [witness a] | max | q=1/10 min s* [witness a] | max |
|---|---|---|---|---|---|---|---|---|---|
| K1 (`@`) | 1, 0 | yes | 1 / 1 | 1.000000 (1,) | 1.000000 | 1.000000 (1,) | 1.000000 | 1.000000 (1,) | 1.000000 |
| K2 (`A_`) | 2, 1 | yes | 2 / 1 | 1.000000 (2,1) | 1.000000 | 1.000000 (2,1) | 1.000000 | 1.000000 (2,1) | 1.000000 |
| P3=K12 (`Bo`) | 3, 2 | yes | 4 / 3 | 0.925926 (2,1,1) | 1.000000 | 0.975309 (2,1,1) | 1.000000 | 0.992171 (2,1,1) | 1.000000 |
| K3 (`Bw`) | 3, 3 | no | 6 / 1 | 1.000000 (3,2,1) | 1.000000 | 1.000000 (3,2,1) | 1.000000 | 1.000000 (3,2,1) | 1.000000 |
| P4 (`Ck`) | 4, 3 | yes | 10 / 5 | 0.925926 (4,3,1,3) | 1.000000 | 0.975309 (4,3,1,3) | 1.000000 | 0.992171 (4,3,1,3) | 1.000000 |
| K13 (`Cs`) | 4, 3 | yes | 8 / 4 | 0.949772 (4,3,1,3) | 1.000000 | 0.945578 (4,3,1,3) | 1.000000 | 0.980263 (4,3,1,3) | 1.000000 |
| C4=K22 (`C]`) | 4, 4 | yes | 18 / 4 | 0.925926 (3,3,1,4) | 0.953930 | 0.968779 (2,3,1,1) | 0.981543 | 0.990822 (2,3,1,1) | 0.993241 |
| paw (`C{`) | 4, 4 | no | 12 / 6 | 0.943988 (4,2,1,3) | 1.000000 | 0.961950 (4,2,1,3) | 1.000000 | 0.986365 (4,2,1,3) | 1.000000 |
| diamond (`C}`) | 4, 5 | no | 18 / 6 | 0.925926 (4,1,3,3) | 1.000000 | 0.967681 (3,2,1,1) | 1.000000 | 0.990453 (3,2,1,1) | 1.000000 |
| K4 (`C~`) | 4, 6 | no | 24 / 1 | 1.000000 (4,3,2,1) | 1.000000 | 1.000000 (4,3,2,1) | 1.000000 | 1.000000 (4,3,2,1) | 1.000000 |
| P5 (`DY_`) | 5, 4 | yes | 25 / 15 | 0.925926 (5,2,4,1,4) | 1.000000 | 0.968335 (2,2,1,1,1) | 1.000000 | 0.990779 (2,2,1,1,1) | 1.000000 |
| `Dk_` | 5, 4 | yes | 26 / 18 | 0.935195 (3,4,3,1,1) | 1.000000 | 0.945578 (4,3,1,3,3) | 1.000000 | 0.980263 (4,3,1,3,3) | 1.000000 |
| K14 (`Ds_`) | 5, 4 | yes | 16 / 5 | 0.967512 (4,3,1,3,1) | 1.000000 | **0.916667** (4,3,1,3,1) | 1.000000 | **0.966366** (4,3,1,3,1) | 1.000000 |
| C5 (`DLo`) | 5, 5 | no | 60 / 6 | 0.925926 (2,5,4,1,4) | 0.969697 | 0.970971 (4,4,3,1,3) | 0.984891 | 0.991222 (4,4,3,1,3) | 0.993868 |
| C4+pend (`D]_`) | 5, 5 | yes | 57 / 36 | 0.925926 (2,5,4,4,1) | 0.981530 | 0.945578 (4,1,3,3,3) | 0.984398 | 0.980263 (4,1,3,3,3) | 0.994219 |
| `Dj_` | 5, 5 | no | 36 / 18 | 0.925926 (5,4,2,1,4) | 1.000000 | 0.961950 (4,5,4,3,1) | 1.000000 | 0.986365 (4,5,4,3,1) | 1.000000 |
| `Dy_` | 5, 5 | no | 30 / 15 | 0.931087 (4,2,3,1,1) | 1.000000 | 0.961950 (5,4,1,2,4) | 1.000000 | 0.986365 (5,4,1,2,4) | 1.000000 |
| `D{_` (cricket) | 5, 5 | no | 24 / 9 | 0.964668 (5,4,1,3,3) | 1.000000 | 0.928171 (5,4,1,3,3) | 1.000000 | 0.971220 (5,4,1,3,3) | 1.000000 |
| K23 (`D]o`) | 5, 6 | yes | 102 / 20 | 0.933333 (4,1,2,2,2) | 0.970821 | 0.945578 (4,1,3,3,3) | 0.968825 | 0.980263 (4,1,3,3,3) | 0.990822 |
| `Dlo` | 5, 6 | no | 72 / 36 | 0.925926 (4,2,4,5,1) | 0.985507 | 0.961950 (5,4,1,4,3) | 0.984399 | 0.986365 (5,4,1,4,3) | 0.994184 |
| `Dto` | 5, 6 | no | 36 / 6 | 0.960534 (3,2,2,1,1) | 1.000000 | 0.937716 (3,2,2,1,1) | 1.000000 | 0.975849 (3,2,2,1,1) | 1.000000 |
| `Dz_` | 5, 6 | no | 54 / 27 | 0.931087 (5,4,2,1,3) | 1.000000 | 0.960178 (4,3,5,1,3) | 1.000000 | 0.986365 (5,4,3,1,4) | 1.000000 |
| `D}_` | 5, 6 | no | 36 / 24 | 0.925926 (2,6,3,4,1) | 1.000000 | 0.937716 (5,1,4,2,4) | 1.000000 | 0.975849 (5,1,4,2,4) | 1.000000 |
| `D^o` | 5, 7 | no | 96 / 30 | 0.925926 (4,4,2,1,5) | 0.968654 | 0.953546 (1,1,3,2,2) | 0.983975 | 0.984697 (4,5,3,1,3) | 0.994149 |
| `D\|o` | 5, 7 | no | 66 / 33 | 0.925926 (2,4,3,1,3) | 1.000000 | 0.947392 (4,2,1,3,3) | 1.000000 | 0.980592 (4,2,1,3,3) | 1.000000 |
| `D}o` | 5, 7 | no | 54 / 10 | 0.949772 (3,1,2,2,2) | 1.000000 | 0.945578 (3,2,1,1,1) | 1.000000 | 0.980263 (3,2,1,1,1) | 1.000000 |
| `D~_` | 5, 7 | no | 48 / 8 | 0.964390 (4,3,2,1,1) | 1.000000 | 0.956363 (4,3,2,1,1) | 1.000000 | 0.982204 (4,3,2,1,1) | 1.000000 |
| W5 (`Dvw`) | 5, 8 | no | 102 / 20 | 0.925926 (2,1,4,3,3) | 1.066667 | 0.952417 (3,1,2,4,4) | 0.982647 | 0.985639 (3,1,2,4,4) | 0.993558 |
| `D~o` | 5, 8 | no | 72 / 18 | 0.943988 (4,1,3,2,2) | 1.000000 | 0.960166 (4,3,2,1,1) | 1.000000 | 0.984328 (4,3,2,1,1) | 1.000000 |
| `D~w` | 5, 9 | no | 96 / 10 | 0.925926 (4,2,1,3,3) | 1.000000 | 0.952188 (4,3,2,1,1) | 1.000000 | 0.985268 (4,3,2,1,1) | 1.000000 |
| K5 (`D~{`) | 5, 10 | no | 120 / 1 | 1.000000 (5,4,3,2,1) | 1.000000 | 1.000000 (5,4,3,2,1) | 1.000000 | 1.000000 (5,4,3,2,1) | 1.000000 |
| C6 (`EqGW`) | 6, 6 | yes | 200 / 22 | 0.932800 (6,5,5,2,2,1) | 0.960206 | 0.968335 (5,4,4,1,5,4) | 0.983547 | 0.990779 (5,4,4,1,5,4) | 0.993742 |
| C6chord = domino (`ElEG`) | 6, 7 | yes | 604 / 159 | **0.921296** (10,6,3,4,1,6) | 0.957424 | 0.947842 (4,3,1,3,1,3) | 0.981585 | 0.980493 (4,3,1,3,1,3) | 0.993739 |
| prism (`E{Sw`) | 6, 9 | no | 768 / 64 | 0.925365 (6,5,2,4,2,1) | 0.974577 | 0.951674 (6,5,4,4,1,5) | 0.974402 | 0.983728 (6,5,4,4,1,5) | 0.989846 |
| K33 (`EFz_`) | 6, 9 | yes | 2042 / 60 | 0.927536 (6,4,4,1,3,8) | 0.969697 | 0.945742 (2,2,2,1,1,1) | 0.965579 | 0.978511 (2,2,2,1,1,1) | 0.985383 |

**Cliques [proved].** On a clique every maximum-a rule is a priority order, and s* = 1 at every π.
- v ∈ f(X₋ᵥ+v) iff X holds no vertex of higher priority. So two vertices u above v cannot both lie in K∩R: u ∈ X ∪ X′ would block v.
- Hence |K∩R| ≤ 1, there are no conflicts, and J_conf = K∩R. Then P(v ∈ J_conf) = P(v ∈ R)·γ_v² = ρ_vγ_v², because v's own coins are independent of the higher vertices' coins. So L_v(0) = 1 for every v.
- The top vertex has γ = 1, so its line falls to L(1) = 1/(2 − π) < 1. The maximum of min_v L_v is therefore 1, attained at λ = 0.

The table agrees: s* = 1 on K₁–K₅.

## 5. Comparison with the all-rule hill-climbs

The hill-climbs of ../NOTES.md §6 (logs/conf_climb_{a,b,c,K}.log) minimize over **all maximum rules and over heterogeneous π**. So their records cannot be compared with the π ≡ q table directly.

The `climb` stage takes, for each climbed graph with n ≤ 6, the π printed in the log, which is rounded there to 3 decimals. At that π it computes the minimum of s* over **all labelled** generic maximum-a rules. The values are screened in floats, and every rule within 1e-9 of the minimum is recomputed in Fractions.
These minima are [numerical: every rule is screened in floats and the exclusion of the non-minimal rules is not certified; each minimizer is recomputed exactly in Fractions at the logged, rounded π]. The log prints that exact fraction. The rounding moves π by at most 5e-4; its effect on the climb's own value is not bounded here.

| graph | all-rule climb record | min over max-a rules at the same π | gap |
|---|---|---|---|
| C₄ | 0.85041 | 0.850443 | +0.00003 |
| C₅ | 0.84948 | 0.849513 | +0.00003 |
| K₂,₃ | 0.85176 | 0.851661 | −0.00010 |
| C₄ + pendant | 0.83340 | 0.848321 | +0.01492 |
| g5c | 0.85320 | 0.871965 | +0.01876 |
| g5d | 0.84582 | 0.859422 | +0.01360 |
| g5e | 0.83212 | 0.891478 | +0.05936 |
| C₆ | 0.85640 | 0.869519 | +0.01312 |
| K₂,₄ | 0.84172 | **0.839115** | −0.00260 |
| K₃,₃ | 0.87588 | 0.871411 | −0.00447 |
| C₆ + chord (domino) | **0.82636** | 0.853565 | +0.02720 |
| prism | 0.85093 | 0.860863 | +0.00993 |
| K₃, K₄, K₅, K₆ | 0.909, 0.883, 0.875, 0.883 | 1 (every max-a rule) | +0.09 to +0.12 |

(K₃,₄, C₇ and C₅∪C₄ have n = 7 and were skipped.)

Reading. The records are float values on conf_repair's 201-point λ grid at the unrounded π, so every comparison below is [numerical]. On the max-a side each minimizer is exact at the rounded π, but the float screen over the other rules is not certified.
- The lowest record, 0.826 on C₆ with a chord, is far below every maximum-a rule at its π: they all give ≥ 0.85356 there (minimum 0.8535647, witness exact) [numerical, float screen].
- On cliques the climbs report 0.875–0.909, but every max-a rule has s* = 1 at every π [proved, §4]. So those records come from maximum rules that are not priority orders.
- On 11 of the 16 graphs compared, the record lies 0.0099–0.12 below the max-a minimum at the rounded π. That is about ten times the largest grid gap seen in the crosscheck (1.03e-3), so those records almost certainly come from rules outside the max-a class [numerical].
- On K₂,₃, K₂,₄ and K₃,₃ the max-a minimum (exact minimizer) at the climb's own π is *below* the climb's record (by up to 0.0045). This illustrates that a local search only bounds the minimum from above.
- At heterogeneous π the max-a minima (0.839–0.891 on the non-cliques) are well below the π ≡ q minima of §4 (≥ 0.9167). On these graphs, heterogeneity of π costs more than the choice of q among 1/2, 1/5, 1/10.

## 6. Consequences for route 1

- [exact computation] For maximum-a rules at q ∈ {1/2, 1/5, 1/10}, every connected graph with n ≤ 5 and C₆, the domino, the prism and K₃,₃ have s* ≥ 11/12 > 3/4. **No small counterexample to the uniform route-1 repair exists in this class.**
- [exact computation] At q = 1/2 the domino (199/216) and the prism (≈ 0.92537) are below every complete bipartite value of conf_bipartite.md's q = 1/2 table (25/27). So the bipartite tables are not the worst case at q = 1/2, even for max-a rules.
- [numerical, §5] The all-rule hill-climb records on most of these graphs need rules that are not maximum-a (on cliques this is [proved]: max-a gives s* = 1). A proof of route 1 restricted to maximum-a rules would therefore not cover the 0.826-type rules. Whether those records persist at π ≡ q is not computed here.
- The small-q behaviour is governed by large graphs (stars with bq ≈ 1.37 approach 0.83245… [cited: conf_bipartite.md §3]), not by n ≤ 6. Route 1 remains **open** on general graphs.
