import ErdosSwarm

/-!
# Checks for the mean excess of normalized prime gaps

The same positive lower bound applies to the excess above one and to the mean
contribution from gaps strictly above the higher cutoff.
-/

open Filter Finset
open ErdosSwarm.Erdos5
open _root_.Erdos5 (normalizedGap)

example : ∃ σ > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    θ * N ≤ ∑ n ∈ range N, max (normalizedGap n - (1 + σ)) 0 :=
  exists_pos_eventually_mul_le_sum_gapExcess

-- The same constants also work at cutoff one and for the full mass above the higher cutoff.
example : ∃ σ > (0 : ℝ), ∃ θ > (0 : ℝ),
    (∀ᶠ N : ℕ in atTop, θ * N ≤ ∑ n ∈ range N, max (normalizedGap n - (1 + σ)) 0) ∧
    (∀ᶠ N : ℕ in atTop, θ * N ≤ ∑ n ∈ range N, max (normalizedGap n - 1) 0) ∧
    (∀ᶠ N : ℕ in atTop,
      θ ≤ (∑ n ∈ range N, (Set.Ioi (1 + σ)).indicator id (normalizedGap n)) / N) := by
  obtain ⟨σ, hσ, θ, hθ, hexcess⟩ := exists_pos_eventually_mul_le_sum_gapExcess
  refine ⟨σ, hσ, θ, hθ, hexcess, ?_, ?_⟩
  · filter_upwards [hexcess] with N hN
    exact hN.trans (sum_le_sum fun n _ => max_le_max_right 0 (by linarith))
  · filter_upwards [hexcess, eventually_gt_atTop 0] with N hN hpos
    rw [le_div_iff₀ (by exact_mod_cast hpos)]
    refine hN.trans (sum_le_sum fun n _ => ?_)
    by_cases h : normalizedGap n ∈ Set.Ioi (1 + σ)
    · rw [Set.indicator_of_mem h, id_eq]
      change 1 + σ < normalizedGap n at h
      exact max_le (by linarith) (by linarith)
    · rw [Set.indicator_of_notMem h]
      exact max_le (sub_nonpos.mpr (le_of_not_gt h)) le_rfl

#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_mul_le_sum_gapExcess
