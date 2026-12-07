import ErdosSwarm

/-! # Checking the mean of the normalized gaps in Erdős Problem 5 -/

open ErdosSwarm.Erdos5 Filter
open scoped Topology

example (N : ℕ) : normalizedGapMean N =
    (∑ n ∈ Finset.range N, _root_.Erdos5.normalizedGap n) / (N : ℝ) := rfl

example : Tendsto (fun N : ℕ =>
    (∑ n ∈ Finset.range N, _root_.Erdos5.normalizedGap n) / (N : ℝ) -
      (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 0) :=
  tendsto_normalizedGapMean_sub_primeRatio

example : ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    a ≤ (∑ n ∈ Finset.range N, _root_.Erdos5.normalizedGap n) / (N : ℝ) ∧
      (∑ n ∈ Finset.range N, _root_.Erdos5.normalizedGap n) / (N : ℝ) ≤ b :=
  eventually_normalizedGapMean_bounds

example (L : ℝ) :
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, _root_.Erdos5.normalizedGap n) / (N : ℝ)) atTop (𝓝 L) ↔
    Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 L) :=
  tendsto_normalizedGapMean_iff L

example : normalizedGapMean 0 = 0 := by simp [normalizedGapMean]

example : normalizedGapMean 2 = 0 := by
  norm_num [normalizedGapMean, Finset.sum_range_succ, _root_.Erdos5.normalizedGap]

example : normalizedGapMean 3 = 2 / Real.log 2 / 3 := by
  norm_num [normalizedGapMean, Finset.sum_range_succ, _root_.Erdos5.normalizedGap, primeGap_two]

#print axioms ErdosSwarm.Erdos5.tendsto_normalizedGapMean_sub_primeRatio
#print axioms ErdosSwarm.Erdos5.eventually_normalizedGapMean_bounds
#print axioms ErdosSwarm.Erdos5.tendsto_normalizedGapMean_iff
