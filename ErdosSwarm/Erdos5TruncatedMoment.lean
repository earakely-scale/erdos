import ErdosSwarm.Erdos5SieveSmallGap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Truncated first moments for Erdős #5

The sieve bound in `Erdos5SieveRicci` gives a density bound `ν ≤ K • volume` for weak limits of
the empirical gap laws. For a cutoff `R = c + s`, the deficit from the cutoff on `[c, R]` is
`R - x`. Its integral against Lebesgue measure is `s² / 2`. Below `c` the deficit is at most
`R`, including for measures that charge negative values. These two estimates give a lower
bound on the truncated first moment with an explicit term for the probability below `c`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace ErdosSwarm.Erdos5

private theorem lintegral_interval_shortfall {c s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ x in Icc c (c + s), ENNReal.ofReal (c + s - x) = ENNReal.ofReal (s ^ 2 / 2) := by
  have hi : IntegrableOn (fun x : ℝ => c + s - x) (Icc c (c + s)) :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Icc c (c + s))] (fun x : ℝ => c + s - x) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => sub_nonneg.mpr hx.2
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right hs),
    intervalIntegral.integral_sub (f := fun _ : ℝ => c + s) (g := fun x : ℝ => x)
      intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul]
  congr 1
  ring

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ≥0} {c s : ℝ}

/-- The truncated first moment and the mass below `c` together control the cutoff `c + s`
when the density is at most `K`. -/
theorem le_lintegral_min_add_shortfall (hν : ν ≤ K • (volume : Measure ℝ))
    (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ENNReal.ofReal (c + s) ≤ (∫⁻ x, ENNReal.ofReal (min x (c + s)) ∂ν) +
      ENNReal.ofReal ((K : ℝ) * s ^ 2 / 2) + ENNReal.ofReal (c + s) * ν (Iio c) := by
  let R := c + s
  let deficit := (Icc c R).indicator (fun x => ENNReal.ofReal (R - x))
  have hdeficit : (∫⁻ x, deficit x ∂ν) ≤ ENNReal.ofReal ((K : ℝ) * s ^ 2 / 2) := calc
    (∫⁻ x, deficit x ∂ν) ≤ ∫⁻ x, deficit x ∂(K • (volume : Measure ℝ)) :=
      lintegral_mono' hν le_rfl
    _ = ENNReal.ofReal ((K : ℝ) * s ^ 2 / 2) := by
      rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        lintegral_indicator measurableSet_Icc, lintegral_interval_shortfall hs,
        mul_div_assoc, ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
  calc ENNReal.ofReal R = ∫⁻ _ : ℝ, ENNReal.ofReal R ∂ν := by simp
    _ ≤ ∫⁻ x, ENNReal.ofReal (min x R) + deficit x +
          (Iio c).indicator (fun _ => ENNReal.ofReal R) x ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only
      by_cases hxc : x < c
      · rw [indicator_of_mem (show x ∈ Iio c from hxc)]
        exact le_add_self
      · have hcx := le_of_not_gt hxc
        by_cases hxR : x ≤ R
        · rw [min_eq_left hxR, show deficit x = ENNReal.ofReal (R - x) from
              indicator_of_mem (show x ∈ Icc c R from ⟨hcx, hxR⟩) _,
            ← ENNReal.ofReal_add (hc.trans hcx) (sub_nonneg.mpr hxR),
            show x + (R - x) = R by abel]
          exact le_self_add
        · rw [min_eq_right (le_of_not_ge hxR)]
          exact le_add_right le_self_add
    _ = (∫⁻ x, ENNReal.ofReal (min x R) ∂ν) + (∫⁻ x, deficit x ∂ν) +
          ENNReal.ofReal R * ν (Iio c) := by
      rw [lintegral_add_right _ (measurable_const.indicator measurableSet_Iio),
        lintegral_add_left (by fun_prop), lintegral_indicator_const measurableSet_Iio]
    _ ≤ _ := by gcongr

/-- With no mass below `c`, the truncated first moment is at least `c + s - K s² / 2`. -/
theorem le_lintegral_min_of_measure_Iio_eq_zero (hν : ν ≤ K • (volume : Measure ℝ))
    (hc : 0 ≤ c) (hs : 0 ≤ s) (h0 : ν (Iio c) = 0) :
    ENNReal.ofReal (c + s - (K : ℝ) * s ^ 2 / 2) ≤
      ∫⁻ x, ENNReal.ofReal (min x (c + s)) ∂ν := by
  rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right]
  simpa [h0] using le_lintegral_min_add_shortfall hν hc hs

/-- At width `1 / K` the lower bound is `c + 1 / (2K)`. -/
theorem add_inv_two_mul_le_lintegral_min (hν : ν ≤ K • (volume : Measure ℝ))
    (hK : 0 < (K : ℝ)) (hc : 0 ≤ c) (h0 : ν (Iio c) = 0) :
    ENNReal.ofReal (c + 1 / (2 * (K : ℝ))) ≤
      ∫⁻ x, ENNReal.ofReal (min x (c + 1 / (K : ℝ))) ∂ν := by
  have h := le_lintegral_min_of_measure_Iio_eq_zero hν hc (s := 1 / (K : ℝ)) (by positivity) h0
  convert h using 2
  field_simp
  ring

end ErdosSwarm.Erdos5
