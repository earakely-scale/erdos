import ErdosSwarm

/-!
# Fixture for Erdős #1008 `folkman` and `three_quarters`

This file imports only the root (`import ErdosSwarm`). It checks that both Results entries have
exactly FC's types and that the literal FC statements follow. It also runs the lemmas the
proof uses on small cases.
-/

open SimpleGraph ErdosSwarm.Erdos1008

/-- The Results entries have FC's types. -/
example : type_of% @_root_.Erdos1008.erdos_1008.variants.folkman :=
  ErdosSwarm.Results.erdos_1008_variants_folkman
example : type_of% @_root_.Erdos1008.erdos_1008.variants.three_quarters :=
  ErdosSwarm.Results.erdos_1008_variants_three_quarters

namespace Erdos1008

/-- The literal FC statement. -/
example (n : ℕ) :
    ((completeBipartiteGraph (Fin n) (Fin (n ^ 2))).edgeSet.ncard = n ^ 3) ∧
      ∀ H ≤ completeBipartiteGraph (Fin n) (Fin (n ^ 2)),
        n ^ 2 + n.choose 2 < H.edgeSet.ncard → cycleGraph 4 ⊑ H :=
  folkman n

/-- The literal FC statement of `three_quarters`. -/
example :
    ¬ ∃ c > (0 : ℝ), ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ H ≤ G, (cycleGraph 4).Free H ∧
        c * (G.edgeSet.ncard : ℝ) ^ (3 / 4 : ℝ) ≤ (H.edgeSet.ncard : ℝ) :=
  three_quarters

end Erdos1008

/-- `n = 0` and `n = 1`: `K_{0,0}` has no edges, `K_{1,1}` has one, and the thresholds are
`0` and `1`. -/
example : (completeBipartiteGraph (Fin 0) (Fin (0 ^ 2))).edgeSet.ncard = 0 := (folkman 0).1
example : (completeBipartiteGraph (Fin 1) (Fin (1 ^ 2))).edgeSet.ncard = 1 := (folkman 1).1
example : 0 ^ 2 + Nat.choose 0 2 = 0 ∧ 1 ^ 2 + Nat.choose 1 2 = 1 := by decide

/-- `n = 2`: `K_{2,4}` has `8` edges, and the threshold is `4 + 1 = 5`. -/
example : (completeBipartiteGraph (Fin 2) (Fin (2 ^ 2))).edgeSet.ncard = 8 := (folkman 2).1
example : 2 ^ 2 + Nat.choose 2 2 = 5 := by decide

/-- `n = 2`: `K_{2,4}` itself is above the threshold, so it contains a `C₄`. -/
example : cycleGraph 4 ⊑ completeBipartiteGraph (Fin 2) (Fin (2 ^ 2)) :=
  (folkman 2).2 _ le_rfl (by rw [(folkman 2).1]; decide)

/-- The same `C₄` built directly from two left and two right vertices. -/
example : cycleGraph 4 ⊑ completeBipartiteGraph (Fin 2) (Fin 4) :=
  cycleGraph_four_isContained (a₁ := 0) (a₂ := 1) (b₁ := 0) (b₂ := 1) (by decide) (by decide)
    (by simp) (by simp) (by simp) (by simp)

/-- The general edge count on an unbalanced pair: `K_{3,5}` has `15` edges. -/
example : (completeBipartiteGraph (Fin 3) (Fin 5)).edgeSet.ncard = 15 := by
  rw [ncard_edgeSet_completeBipartiteGraph]; simp

/-- The general bound for `α = Fin 3`, `β = Fin 5`: a `C₄`-free subgraph has at most
`5 + 3 = 8` edges. -/
example (H : SimpleGraph (Fin 3 ⊕ Fin 5)) (hH : H ≤ completeBipartiteGraph (Fin 3) (Fin 5))
    (hfree : ¬ cycleGraph 4 ⊑ H) : H.edgeSet.ncard ≤ 8 := by
  simpa using ncard_edgeSet_le_of_not_isContained H hH hfree

/-- `d ≤ 1 + C(d, 2)`, with equality exactly at `d = 1, 2`. -/
example : ∀ d ∈ Finset.range 12, d ≤ 1 + d.choose 2 := by decide
example : (Finset.range 12).filter (fun d => d = 1 + d.choose 2) = {1, 2} := by decide
example (d : ℕ) : d ≤ 1 + d.choose 2 := le_one_add_choose_two d

/-- `cycleGraph 4` is the 4-cycle `0 - 1 - 2 - 3 - 0`. -/
example : (cycleGraph 4).Adj 0 1 ∧ (cycleGraph 4).Adj 1 2 ∧ (cycleGraph 4).Adj 2 3 ∧
    (cycleGraph 4).Adj 3 0 ∧ ¬ (cycleGraph 4).Adj 0 2 ∧ ¬ (cycleGraph 4).Adj 1 3 := by
  simp only [cycleGraph_adj]; decide

/-- The numbers behind `three_quarters` at `n = 16`: `n² + C(n,2) = 376 ≤ 2n² = 512`, and
`(n³)^{3/4} = 512 = n²·n^{1/4}` with `n^{1/4} = 2`. -/
example : 16 ^ 2 + Nat.choose 16 2 = 376 ∧ 376 ≤ 2 * 16 ^ 2 := by decide
example : ((16 : ℝ) ^ 3) ^ (3 / 4 : ℝ) = 512 := by
  rw [show ((16 : ℝ) ^ 3) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

#print axioms folkman
#print axioms three_quarters
#print axioms ErdosSwarm.Results.erdos_1008_variants_three_quarters
#print axioms ErdosSwarm.Results.erdos_1008_variants_folkman
#print axioms ncard_edgeSet_le_of_not_isContained
#print axioms cycleGraph_four_isContained
