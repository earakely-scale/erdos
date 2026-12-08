import ErdosSwarm

/-! Root-import checks for the conditional small-gap bound from a sieve bound. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace CheckSieveSmallGap

open ErdosSwarm.Erdos5

/-- The main bound, written out over FC's `limitPointSet`. -/
example (K : ℝ≥0) (hK : SieveBound K) (M c : ℝ)
    (hM : ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M)
    (hc : ∀ x ∈ _root_.Erdos5.limitPointSet, c ≤ x) : c + 1 / (4 * K) ≤ M :=
  add_inv_four_mul_le_of_sieveBound hK hM hc

/-- With `K = 3` and the Erdős 1940 shape: under the prime number theorem some limit point is at
most `11 / 12`. -/
example (hK : SieveBound 3)
    (hpnt : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 1)) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 11 / 12 := by
  obtain ⟨x, hx, hle⟩ := exists_mem_limitPointSet_le_one_sub_of_sieveBound hK hpnt
  exact ⟨x, hx, by norm_num at hle; linarith⟩

/-- The strict form: some limit point is below `1`. -/
example (K : ℝ≥0) (hK : SieveBound K)
    (hpnt : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 1)) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x < 1 :=
  exists_mem_limitPointSet_lt_one_of_sieveBound hK hpnt

/-- The PNT hypothesis is the same as the prefix means tending to `1`. -/
example (hpnt : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 1)) :
    Tendsto normalizedGapMean atTop (𝓝 1) :=
  (tendsto_normalizedGapMean_iff 1).mpr hpnt

/-- Unconditionally (Chebyshev), the prefix means are eventually bounded, so under the sieve bound
alone some limit point lies `1 / (4K)` below that bound. -/
example (K : ℝ≥0) (hK : SieveBound K) :
    ∃ b : ℝ, ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ b - 1 / (4 * K) := by
  obtain ⟨_, _, b, _, hb⟩ := eventually_normalizedGapMean_bounds
  exact ⟨b, exists_mem_limitPointSet_le_of_sieveBound hK (hb.mono fun _ h => h.2)⟩

/-- The sieve bound forces `K ≠ 0`. -/
example : ¬ SieveBound 0 := fun h => ne_zero_of_sieveBound h rfl

/-- The density step on the uniform law on `[0, 1]` (`K = 1`, `c = 0`, `s = 1/2`): its first
moment truncated at `1/2` is at least `1/4`. -/
example : ENNReal.ofReal (1 / 4) ≤
    ∫⁻ x, ENNReal.ofReal (min x (0 + 1 / 2)) ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have h := le_lintegral_min (K := 1) (ν := volume.restrict (Icc (0 : ℝ) 1))
    (by simpa using Measure.restrict_le_self) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by
      have he : Iio (0 : ℝ) ∩ Icc 0 1 = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        linarith
      rw [Measure.restrict_apply measurableSet_Iio, he, measure_empty])
  convert h using 2
  norm_num

/-- The truncated first moment of an empirical law is at most the prefix mean. -/
example (N : ℕ) (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x R) ∂(empiricalGapLaw N : Measure ℝ) ≤
      ENNReal.ofReal (normalizedGapMean (N + 1)) :=
  lintegral_min_empiricalGapLaw_le N R

end CheckSieveSmallGap

#print axioms ErdosSwarm.Erdos5.add_inv_four_mul_le_of_sieveBound
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_le_of_sieveBound
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_le_one_sub_of_sieveBound
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_lt_one_of_sieveBound
#print axioms ErdosSwarm.Erdos5.le_lintegral_min
