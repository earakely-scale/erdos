import ErdosSwarm.Erdos5SieveBoundUnconditional
import ErdosSwarm.Erdos5MulWindowMean
import ErdosSwarm.Erdos5GoodPrefixProfile
import ErdosSwarm.Erdos5DensityWindows

/-!
# Normalized prime gaps in `(0,1)` have positive lower density (Erdős #5)

Let `A = {n | normalizedGap n ∈ (0,1)}`. This file proves, unconditionally, that some
`θ > 0` satisfies `θ ≤ A.partialDensity univ N` for every large `N`. Equivalently, the
literal count `#{n < N | normalizedGap n ∈ (0,1)}` eventually exceeds `θ N`, and
`A.lowerDensity univ` is positive.

The proof assembles accepted pieces:
* `exists_sieveBound` supplies a sieve constant `K`;
* `exists_pos_eventually_lt_partialDensity_of_mean_le` (with `c = 1`) gives `ε > 0` such that
  every long prefix of normalized-gap mean at most `1 + ε` has density above
  `q = gapMassProfile K 1 / 2 > 0` in `(0,1)`;
* `exists_mul_window_normalizedGapMean_le` gives such a prefix in every window `[X, D X]`;
* `eventually_lt_partialDensity_of_window` turns these windows into the bound `θ = q / (2 D)`
  at every large prefix.
-/

open Filter Set

namespace ErdosSwarm.Erdos5

/-- **Window form.** For some `q > 0` and `D > 1`, every large window `[X, D X]` contains a
prefix length `N` at which the normalized gaps in `(0,1)` have density at least `q`. -/
theorem exists_mul_window_le_partialDensity_smallGap :
    ∃ q > (0 : ℝ), ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      q ≤ {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 1}.partialDensity univ N := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  have hb : 0 < gapMassProfile K 1 := by
    rw [gapMassProfile_one]
    positivity
  obtain ⟨ε, hε, hgood⟩ :=
    exists_pos_eventually_lt_partialDensity_of_mean_le hK zero_le_one (half_lt_self hb)
  obtain ⟨D, hD, hw⟩ := exists_mul_window_normalizedGapMean_le hε
  refine ⟨_, half_pos hb, D, hD, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hgood
  filter_upwards [hw, eventually_ge_atTop N₀] with X hX hXN
  obtain ⟨N, hN, hmean⟩ := hX
  exact ⟨N, hN, (hN₀ N (hXN.trans (Finset.mem_Icc.mp hN).1) hmean).le⟩

/-- **Main theorem.** The normalized prime gaps in `(0,1)` have positive lower density in the
strong form: one `θ > 0` bounds the partial density from below at every large prefix. -/
theorem exists_pos_eventually_le_partialDensity_smallGap :
    ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      θ ≤ {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 1}.partialDensity univ N := by
  obtain ⟨q, hq, D, hD, hw⟩ := exists_mul_window_le_partialDensity_smallGap
  have hD0 : 0 < D := by omega
  have hqD : 0 < q / D := div_pos hq (by exact_mod_cast hD0)
  refine ⟨q / D / 2, half_pos hqD, ?_⟩
  exact (eventually_lt_partialDensity_of_window hD0 hq.le hw (half_lt_self hqD)).mono
    fun _ h => h.le

open scoped Classical in
/-- **Literal count.** For some `θ > 0`, eventually `θ N` is less than the number of `n < N`
whose normalized gap lies in `(0,1)`. -/
theorem exists_pos_eventually_mul_lt_card_smallGap :
    ∃ θ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, θ * N <
      (((Finset.range N).filter fun n => _root_.Erdos5.normalizedGap n ∈ Ioo 0 1).card : ℝ) := by
  obtain ⟨q, hq, D, hD, hw⟩ := exists_mul_window_le_partialDensity_smallGap
  have hD0 : 0 < D := by omega
  have hqD : 0 < q / D := div_pos hq (by exact_mod_cast hD0)
  refine ⟨q / D / 2, half_pos hqD, ?_⟩
  filter_upwards [eventually_mul_lt_card_of_window hD0 hq.le hw (half_lt_self hqD)] with N hN
  convert hN using 4

/-- **Lower density.** The normalized prime gaps in `(0,1)` have positive lower natural
density. -/
theorem lowerDensity_smallGap_pos :
    0 < {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ioo 0 1}.lowerDensity univ := by
  obtain ⟨q, hq, D, hD, hw⟩ := exists_mul_window_le_partialDensity_smallGap
  exact lowerDensity_pos_of_window (by omega) hq hw

end ErdosSwarm.Erdos5
