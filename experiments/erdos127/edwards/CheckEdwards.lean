import ErdosSwarm

/-!
# Checks for Erdős Problem 127, `variants.edwards`

The FC statement `erdos_127.variants.edwards` is restated token for token and proved from the
Results export. For the triangle (`m = 3`) the bound is `3 / 2 + (√25 - 1) / 8 = 2`, so some
bipartite subgraph of `K₃` has two edges, which is sharp. The axioms of the export are pinned.
-/

open Filter Asymptotics SimpleGraph

namespace Erdos127

theorem erdos_127.variants.edwards' {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeSet.ncard : ℝ) / 2 + (√(8 * G.edgeSet.ncard + 1) - 1) / 8 ≤ H.edgeSet.ncard :=
  ErdosSwarm.Results.erdos_127_variants_edwards G

end Erdos127

/-- The triangle `K₃` has a bipartite subgraph with two edges. -/
example : ∃ H : SimpleGraph (Fin 3), H ≤ ⊤ ∧ H.IsBipartite ∧ 2 ≤ H.edgeSet.ncard := by
  obtain ⟨H, hle, hbip, hH⟩ :=
    ErdosSwarm.Results.erdos_127_variants_edwards (⊤ : SimpleGraph (Fin 3))
  have h3 : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
    rfl
  have h25 : √(8 * ((3 : ℕ) : ℝ) + 1) = 5 := by
    rw [show 8 * ((3 : ℕ) : ℝ) + 1 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h3, h25] at hH
  refine ⟨H, hle, hbip, ?_⟩
  exact_mod_cast (by linarith : (2 : ℝ) ≤ H.edgeSet.ncard)

/-- info: 'ErdosSwarm.Results.erdos_127_variants_edwards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_127_variants_edwards
