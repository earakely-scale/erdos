import ErdosSwarm

/-! # Checks of the truncated first moment bounds for Erdős #5 -/

open ErdosSwarm.Erdos5 MeasureTheory Set
open scoped ENNReal NNReal

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ≥0} {c s : ℝ}

example (hν : ν ≤ K • volume) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ENNReal.ofReal (c + s) ≤ (∫⁻ x, ENNReal.ofReal (min x (c + s)) ∂ν) +
      ENNReal.ofReal ((K : ℝ) * s ^ 2 / 2) + ENNReal.ofReal (c + s) * ν (Iio c) :=
  le_lintegral_min_add_shortfall hν hc hs

example (hν : ν ≤ K • volume) (hc : 0 ≤ c) (hs : 0 ≤ s) (h0 : ν (Iio c) = 0) :
    ENNReal.ofReal (c + s - (K : ℝ) * s ^ 2 / 2) ≤
      ∫⁻ x, ENNReal.ofReal (min x (c + s)) ∂ν :=
  le_lintegral_min_of_measure_Iio_eq_zero hν hc hs h0

example (hν : ν ≤ K • volume) (hK : 0 < (K : ℝ)) (hc : 0 ≤ c) (h0 : ν (Iio c) = 0) :
    ENNReal.ofReal (c + 1 / (2 * (K : ℝ))) ≤
      ∫⁻ x, ENNReal.ofReal (min x (c + 1 / (K : ℝ))) ∂ν :=
  add_inv_two_mul_le_lintegral_min hν hK hc h0

private noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw :=
  ⟨by simp [unitLaw, Real.volume_Icc]⟩

private theorem unitLaw_Iio_zero : unitLaw (Iio 0) = 0 := by
  have hd : Disjoint (Iio (0 : ℝ)) (Icc 0 1) :=
    disjoint_left.mpr fun _ hx hy => (not_lt_of_ge hy.1) hx
  rw [unitLaw, Measure.restrict_apply measurableSet_Iio, hd.inter_eq, measure_empty]

/-- The unit uniform law satisfies the hypotheses and attains the optimized bound. -/
example : ENNReal.ofReal (1 / 2 : ℝ) = ∫⁻ x, ENNReal.ofReal (min x 1) ∂unitLaw := by
  have hν : unitLaw ≤ (1 : ℝ≥0) • volume := by simpa using
    (Measure.restrict_le_self : volume.restrict (Icc (0 : ℝ) 1) ≤ volume)
  have hlower := add_inv_two_mul_le_lintegral_min hν (by norm_num) (c := 0) le_rfl unitLaw_Iio_zero
  refine le_antisymm (by simpa using hlower) ?_
  apply le_of_eq
  calc (∫⁻ x, ENNReal.ofReal (min x 1) ∂unitLaw) =
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal x :=
      setLIntegral_congr_fun measurableSet_Icc fun _ hx => by rw [min_eq_left hx.2]
    _ = ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, x) := by
      apply (ofReal_integral_eq_lintegral_ofReal continuous_id.continuousOn.integrableOn_Icc _).symm
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num

#print axioms ErdosSwarm.Erdos5.le_lintegral_min_add_shortfall
#print axioms ErdosSwarm.Erdos5.le_lintegral_min_of_measure_Iio_eq_zero
#print axioms ErdosSwarm.Erdos5.add_inv_two_mul_le_lintegral_min
