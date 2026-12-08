import ErdosSwarm

/-! # Checks of the split-moment estimate for Erdős #5 -/

open ErdosSwarm.Erdos5 MeasureTheory Set
open scoped ENNReal NNReal

example {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ≥0} {c : ℝ}
    (hν : ν ≤ K • volume) (hK : 0 < (K : ℝ)) (h0 : ν (Iio 0) = 0) (hc : 0 ≤ c) :
    let p := ν.real (Iio c)
    ENNReal.ofReal (c * (1 - p) + (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ))) ≤
      ∫⁻ x, ENNReal.ofReal (min x (c + 1 / (K : ℝ))) ∂ν :=
  split_mass_le_lintegral_min hν hK h0 hc

private noncomputable abbrev unitLaw : Measure ℝ := volume.restrict (Icc 0 1)

private instance : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Icc]⟩

private theorem unitLaw_mass {c : ℝ} (hc : c ∈ Icc 0 1) : unitLaw.real (Iio c) = c := by
  have hset : Iio c ∩ Icc 0 1 = Ico 0 c := by
    ext x
    exact ⟨fun ⟨hlt, h⟩ => ⟨h.1, hlt⟩, fun ⟨h0, hlt⟩ => ⟨hlt, h0, hlt.le.trans hc.2⟩⟩
  rw [measureReal_def, unitLaw, Measure.restrict_apply measurableSet_Iio, hset,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc.1]

/-- The uniform law on `[0,1]` attains the estimate for every cutoff in its support. -/
private theorem unitLaw_sharp {c : ℝ} (hc : c ∈ Icc 0 1) :
    unitLaw.real (Iio c) = c ∧
      ENNReal.ofReal (1 / 2 : ℝ) = ∫⁻ x, ENNReal.ofReal (min x (c + 1)) ∂unitLaw := by
  have hdom : unitLaw ≤ (1 : ℝ≥0) • volume := by simpa using Measure.restrict_le_self
  have h0 : unitLaw (Iio 0) = 0 := by
    rw [← ofReal_measureReal (measure_ne_top unitLaw (Iio 0)), unitLaw_mass (by norm_num)]
    simp
  have hlower := split_mass_le_lintegral_min hdom (by norm_num) h0 hc.1
  dsimp only at hlower
  rw [unitLaw_mass hc, NNReal.coe_one, mul_one, div_one,
    show c * (1 - c) + (c ^ 2 + (1 - c) ^ 2) / 2 = 1 / 2 by ring] at hlower
  refine ⟨unitLaw_mass hc, le_antisymm hlower (le_of_eq ?_)⟩
  calc
    (∫⁻ x, ENNReal.ofReal (min x (c + 1)) ∂unitLaw) =
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal x := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact congrArg ENNReal.ofReal (min_eq_left (hx.2.trans (by linarith [hc.1])))
    _ = ENNReal.ofReal (∫ x in Icc (0 : ℝ) 1, x) := by
      apply (ofReal_integral_eq_lintegral_ofReal continuous_id.continuousOn.integrableOn_Icc _).symm
      exact (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
    _ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      norm_num

example : unitLaw.real (Iio 0) = 0 ∧
    ENNReal.ofReal (1 / 2 : ℝ) = ∫⁻ x, ENNReal.ofReal (min x 1) ∂unitLaw := by
  simpa using unitLaw_sharp (c := 0) (by norm_num)

example : unitLaw.real (Iio (1 / 2)) = 1 / 2 ∧
    ENNReal.ofReal (1 / 2 : ℝ) = ∫⁻ x, ENNReal.ofReal (min x (3 / 2)) ∂unitLaw := by
  simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using
    unitLaw_sharp (c := 1 / 2) (by norm_num)

example : unitLaw.real (Iio 1) = 1 ∧
    ENNReal.ofReal (1 / 2 : ℝ) = ∫⁻ x, ENNReal.ofReal (min x 2) ∂unitLaw := by
  simpa only [one_add_one_eq_two] using unitLaw_sharp (c := 1) (by norm_num)

#print axioms ErdosSwarm.Erdos5.split_mass_le_lintegral_min
