import ErdosSwarm

/-!
# Prefix proportions below the sharp gap-mass profile

These examples check the mean and density at the same prefix length, including the
linear count of indices strictly below that length.
-/

open ErdosSwarm.Erdos5 Filter Set
open scoped Classical NNReal

example {K : ℝ≥0} (hK : SieveBound K) {c θ : ℝ} (hc : 0 ≤ c)
    (hθ : θ < gapMassProfile K c) :
    ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ < {n : ℕ | Erdos5.normalizedGap n ∈ Ioo 0 c}.partialDensity univ N :=
  exists_pos_eventually_lt_partialDensity_of_mean_le hK hc hθ

example {K : ℝ≥0} (hK : SieveBound K) {θ : ℝ}
    (hθ : θ < 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2))) :
    ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ < {n : ℕ | Erdos5.normalizedGap n ∈ Ioo 0 1}.partialDensity univ N :=
  exists_pos_eventually_lt_partialDensity_of_mean_le hK zero_le_one (by
    rwa [gapMassProfile_one])

private theorem positive_threshold {K : ℝ≥0} (hK : SieveBound K) {c : ℝ}
    (hc : 1 - 1 / (2 * (K : ℝ)) < c) :
    ∃ θ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ < {n : ℕ | Erdos5.normalizedGap n ∈ Ioo 0 c}.partialDensity univ N := by
  have hhalf := half_le_of_sieveBound hK
  have hpos : 0 < (K : ℝ) := by linarith
  have hinv : 1 / (2 * (K : ℝ)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ c := by linarith
  have hb := (gapMassProfile_pos_iff hpos hc0).mpr hc
  exact ⟨gapMassProfile K c / 2, half_pos hb,
    exists_pos_eventually_lt_partialDensity_of_mean_le hK hc0 (half_lt_self hb)⟩

-- The unconditional sieve theorem supplies one K for every cutoff above the threshold.
example : ∃ K : ℝ≥0, SieveBound K ∧ ∀ c : ℝ, 1 - 1 / (2 * (K : ℝ)) < c →
    ∃ θ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ < {n : ℕ | Erdos5.normalizedGap n ∈ Ioo 0 c}.partialDensity univ N := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  exact ⟨K, hK, fun _ hc => positive_threshold hK hc⟩

private theorem count_div_prefix_length {K : ℝ≥0} (hK : SieveBound K) {c θ : ℝ} (hc : 0 ≤ c)
    (hθ : θ < gapMassProfile K c) :
    ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ < (((Finset.range N).filter fun n => Erdos5.normalizedGap n ∈ Ioo 0 c).card : ℝ) / N := by
  simpa only [partialDensity_univ_eq, mem_ofPred_eq] using
    exists_pos_eventually_lt_partialDensity_of_mean_le hK hc hθ

example {K : ℝ≥0} (hK : SieveBound K) {c θ : ℝ} (hc : 0 ≤ c)
    (hθ : θ < gapMassProfile K c) :
    ∃ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε →
      θ * N < (((Finset.range N).filter fun n => Erdos5.normalizedGap n ∈ Ioo 0 c).card : ℝ) := by
  obtain ⟨ε, hε, h⟩ := count_div_prefix_length hK hc hθ
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with N hN hpos hmean
  exact (lt_div_iff₀ (Nat.cast_pos.mpr hpos)).mp (hN hmean)

#print axioms ErdosSwarm.Erdos5.exists_pos_eventually_lt_partialDensity_of_mean_le
