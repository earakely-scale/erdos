import ErdosSwarm

/-! Literal count and lower-density consequences of the small-gap window theorem. -/

open Filter Finset Set
open ErdosSwarm.Erdos5
open _root_.Erdos5 (normalizedGap)
open scoped Classical

example (r : ℕ) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      θ * N ≤ (((range N).filter fun n => normalizedGap (n + r) ≤ 1 - η ∧
        ∀ j ≤ 2 * r, η ≤ normalizedGap (n + j)).card : ℝ) :=
  exists_pos_eventually_mul_le_card_smallGapWindow r

example :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      θ * N ≤ (((range N).filter fun n => normalizedGap n ∈ Icc η (1 - η)).card : ℝ) := by
  obtain ⟨η, hη, θ, hθ, h⟩ := exists_pos_eventually_mul_le_card_smallGapWindow 0
  exact ⟨η, hη, θ, hθ, by simpa [Set.mem_Icc, and_comm] using h⟩

example :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2),
      0 < {n : ℕ | normalizedGap (n + 1) ≤ 1 - η ∧
        ∀ j ≤ 2, η ≤ normalizedGap (n + j)}.lowerDensity univ := by
  obtain ⟨η, hη, θ, hθ, h⟩ := exists_pos_eventually_mul_le_card_smallGapWindow 1
  let A := {n : ℕ | normalizedGap (n + 1) ≤ 1 - η ∧ ∀ j ≤ 2, η ≤ normalizedGap (n + j)}
  have hf : ∀ᶠ N : ℕ in atTop, θ ≤ A.partialDensity univ N := by
    filter_upwards [h, eventually_gt_atTop 0] with N hN hpos
    rw [partialDensity_univ_eq, le_div_iff₀ (by exact_mod_cast hpos)]
    simpa only [A, Set.mem_ofPred_eq, Nat.mul_one] using hN
  exact ⟨η, hη, hθ.trans_le
    (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (A.partialDensity_le_one univ)) hf)⟩

example :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      θ * N ≤ (((range N).filter fun n => normalizedGap (n + 2) ≤ 1 - η ∧
        ∀ j ≤ 4, η ≤ normalizedGap (n + j)).card : ℝ) := by
  obtain ⟨η, hη, θ, hθ, h⟩ := exists_pos_eventually_mul_le_card_smallGapWindow 2
  refine ⟨η, hη, θ, hθ, ?_⟩
  filter_upwards [h] with N hN
  apply hN.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro n hn
  simpa only [mem_filter, Nat.reduceMul] using hn

#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_mul_le_card_smallGapWindow
