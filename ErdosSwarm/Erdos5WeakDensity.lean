import ErdosSwarm.Erdos5EmpiricalLaw
import ErdosSwarm.Erdos5GapDensity
import FormalConjectures.ErdosProblems.«234»
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.CDF

/-!
# Natural densities from weak convergence of normalized prime-gap laws

Portmanteau converts weak convergence of the full sequence of empirical laws into natural
densities on sets whose boundaries have zero limiting mass. If the limit gives every singleton
mass zero, the strict-threshold probabilities form a continuous witness to Erdős #234.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace ErdosSwarm.Erdos5

/-- The law at `N` samples exactly the indices counted by the partial density at `N + 1`. -/
theorem empiricalGapLaw_real_eq_partialDensity (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalGapLaw N : Measure ℝ).real s =
      {n : ℕ | _root_.Erdos5.normalizedGap n ∈ s}.partialDensity univ (N + 1) := by
  classical
  rw [measureReal_def, empiricalGapLaw_apply N hs, ENNReal.toReal_ofReal (by positivity),
    partialDensity_univ_eq]
  simp

/-- The indices of gaps in a measurable continuity set have density equal to its limiting mass. -/
theorem hasDensity_normalizedGap_mem_of_tendsto {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) {s : Set ℝ} (hs : MeasurableSet s)
    (hbd : (μ : Measure ℝ) (frontier s) = 0) :
    HasDensity {n : ℕ | _root_.Erdos5.normalizedGap n ∈ s} ((μ : Measure ℝ).real s) := by
  unfold HasDensity
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hbd
  exact ((ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) s)).comp h).congr fun N =>
    empiricalGapLaw_real_eq_partialDensity N hs

/-- An individual strict threshold only requires zero limiting mass at that threshold. -/
theorem hasDensity_normalizedGap_lt_of_tendsto {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) {c : ℝ} (hc : (μ : Measure ℝ) {c} = 0) :
    HasDensity {n : ℕ | _root_.Erdos5.normalizedGap n < c} ((μ : Measure ℝ).real (Iio c)) :=
  hasDensity_normalizedGap_mem_of_tendsto (s := Iio c) hμ measurableSet_Iio
    (by rwa [frontier_Iio])

/-- For a law with null singletons the strict-threshold probabilities are continuous. -/
theorem continuous_measureReal_Iio (μ : ProbabilityMeasure ℝ) [NullSingletonClass (μ : Measure ℝ)] :
    Continuous (fun c : ℝ => (μ : Measure ℝ).real (Iio c)) := by
  let F := cdf (μ : Measure ℝ)
  have heq (c : ℝ) : (μ : Measure ℝ).real (Iio c) = F c :=
    (measureReal_congr Iio_ae_eq_Iic).trans (cdf_eq_real _ c).symm
  simp only [heq]
  refine continuous_iff_continuousAt.mpr fun c => ?_
  apply F.mono.continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [F.rightLim_eq]
  apply le_antisymm (F.mono.leftLim_le le_rfl)
  have hz : F.measure {c} = 0 := by
    rw [show F.measure = (μ : Measure ℝ) from measure_cdf _, measure_singleton]
  rwa [F.measure_singleton, ENNReal.ofReal_eq_zero, sub_nonpos] at hz

/-- Weak convergence to an atomless law supplies the continuous density function in Erdős #234. -/
theorem erdos_234_of_tendsto_empiricalGapLaw {μ : ProbabilityMeasure ℝ}
    [NullSingletonClass (μ : Measure ℝ)] (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) :
    type_of% @_root_.Erdos234.erdos_234 := by
  refine ⟨fun c => (μ : Measure ℝ).real (Iio (c : ℝ)),
    (continuous_measureReal_Iio μ).comp continuous_subtype_val, fun c => ?_⟩
  exact hasDensity_normalizedGap_lt_of_tendsto (c := (c : ℝ)) hμ (measure_singleton _)

end ErdosSwarm.Erdos5
