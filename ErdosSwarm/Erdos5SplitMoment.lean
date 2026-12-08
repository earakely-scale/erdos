import ErdosSwarm.Erdos5TruncatedMoment

/-!
# A lower bound for the truncated first moment in terms of the mass below a cutoff

Let a nonnegative random variable have law dominated by `K` times Lebesgue measure. If the
mass below `c` is `p`, the two parts of the law have masses `p` and `1 - p`, with lower
endpoints `0` and `c`. Normalizing a part of mass `m > 0` changes its density bound to
`K / m`. The one-sided moment estimate in `Erdos5TruncatedMoment` then gives a contribution
of at least the endpoint times `m`, plus `m² / (2K)`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ErdosSwarm.Erdos5

/-- The contribution of a measure of mass `m` supported on `[a, ∞)`, for any truncation
past `a + m/K`. -/
private theorem mass_moment_le_lintegral_min {μ : Measure ℝ} {m K : ℝ≥0} {a R : ℝ}
    (hmass : μ univ = m) (hμ : μ ≤ K • volume) (hK : 0 < (K : ℝ))
    (ha : 0 ≤ a) (h0 : μ (Iio a) = 0) (hR : a + (m : ℝ) / K ≤ R) :
    ENNReal.ofReal (a * m + (m : ℝ) ^ 2 / (2 * K)) ≤
      ∫⁻ x, ENNReal.ofReal (min x R) ∂μ := by
  by_cases hm : m = 0
  · simp [hm]
  let ρ := m⁻¹ • μ
  have : IsProbabilityMeasure ρ := ⟨by
    rw [show ρ = m⁻¹ • μ from rfl, Measure.coe_nnreal_smul_apply, hmass,
      ← ENNReal.coe_mul, inv_mul_cancel₀ hm, ENNReal.coe_one]⟩
  have hρ : ρ ≤ (m⁻¹ * K) • volume := by
    rw [← smul_smul]
    intro s
    simp only [ρ, Measure.coe_nnreal_smul_apply]
    exact mul_le_mul le_rfl (hμ s) zero_le zero_le
  have hmpos : 0 < (m : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hm)
  have hcap : 0 < ((m⁻¹ * K : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_inv]
    positivity
  have hρ0 : ρ (Iio a) = 0 := by simp [ρ, h0]
  have h := add_inv_two_mul_le_lintegral_min hρ hcap ha hρ0
  rw [NNReal.coe_mul, NNReal.coe_inv,
    show 1 / (2 * ((m : ℝ)⁻¹ * K)) = m / (2 * (K : ℝ)) by field_simp,
    show 1 / ((m : ℝ)⁻¹ * K) = m / (K : ℝ) by field_simp] at h
  have hbig := h.trans (lintegral_mono (μ := ρ) fun x =>
    ENNReal.ofReal_le_ofReal (min_le_min_left x hR))
  calc
    ENNReal.ofReal (a * m + (m : ℝ) ^ 2 / (2 * K)) =
        (m : ℝ≥0∞) * ENNReal.ofReal (a + m / (2 * (K : ℝ))) := by
      rw [show a * m + (m : ℝ) ^ 2 / (2 * K) = m * (a + m / (2 * (K : ℝ))) by ring,
        ENNReal.ofReal_mul hmpos.le, ENNReal.ofReal_coe_nnreal]
    _ ≤ (m : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (min x R) ∂ρ :=
      mul_le_mul le_rfl hbig zero_le zero_le
    _ = ∫⁻ x, ENNReal.ofReal (min x R) ∂(m • ρ) := (lintegral_smul_measure (μ := ρ) m _).symm
    _ = _ := by rw [show m • ρ = μ by simp [ρ, smul_smul, hm]]

/-- If a nonnegative probability law with density at most `K` places mass `p` below `c`,
its truncated first moment is at least `c (1-p) + (p² + (1-p)²)/(2K)`. -/
theorem split_mass_le_lintegral_min {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {K : ℝ≥0} {c : ℝ} (hν : ν ≤ K • volume) (hK : 0 < (K : ℝ))
    (h0 : ν (Iio 0) = 0) (hc : 0 ≤ c) :
    let p := ν.real (Iio c)
    ENNReal.ofReal (c * (1 - p) + (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ))) ≤
      ∫⁻ x, ENNReal.ofReal (min x (c + 1 / (K : ℝ))) ∂ν := by
  dsimp only
  let p := ν.real (Iio c)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  let leftMass : ℝ≥0 := ⟨p, hp0⟩
  let rightMass : ℝ≥0 := ⟨1 - p, sub_nonneg.mpr hp1⟩
  have hl : (ν.restrict (Iio c)) univ = (leftMass : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_coe_nnreal]
    exact (ofReal_measureReal (measure_ne_top ν (Iio c))).symm
  have hr : (ν.restrict (Iio c)ᶜ) univ = (rightMass : ℝ≥0∞) := by
    rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_coe_nnreal]
    change ν (Iio c)ᶜ = ENNReal.ofReal (1 - ν.real (Iio c))
    rw [← probReal_univ (μ := ν), ← measureReal_compl measurableSet_Iio, ofReal_measureReal]
  have hleft := mass_moment_le_lintegral_min hl (Measure.restrict_le_self.trans hν) hK
    (a := 0) le_rfl (by
      rw [Measure.restrict_apply measurableSet_Iio]
      exact measure_mono_null inter_subset_left h0)
    (R := c + 1 / (K : ℝ)) (by
      change 0 + p / K ≤ c + 1 / (K : ℝ)
      linarith [div_le_div_of_nonneg_right hp1 hK.le])
  have hright := mass_moment_le_lintegral_min hr (Measure.restrict_le_self.trans hν) hK
    hc (by rw [Measure.restrict_apply measurableSet_Iio, inter_compl_self, measure_empty])
    (R := c + 1 / (K : ℝ)) (by
      apply add_le_add_right
      exact div_le_div_of_nonneg_right (sub_le_self 1 hp0) hK.le)
  refine le_trans ?_ ((add_le_add hleft hright).trans_eq (lintegral_add_compl _ measurableSet_Iio))
  change ENNReal.ofReal (c * (1 - p) + (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ))) ≤
    ENNReal.ofReal (0 * p + p ^ 2 / (2 * K)) +
      ENNReal.ofReal (c * (1 - p) + (1 - p) ^ 2 / (2 * K))
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end ErdosSwarm.Erdos5
