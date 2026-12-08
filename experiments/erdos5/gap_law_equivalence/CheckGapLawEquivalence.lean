import ErdosSwarm

/-! Root-import checks for the probability-law characterization of Erdős #234. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped NNReal Topology

example : (type_of% @_root_.Erdos234.erdos_234) ↔ ∃ μ : ProbabilityMeasure ℝ,
    NullSingletonClass (μ : Measure ℝ) ∧ Tendsto empiricalGapLaw atTop (𝓝 μ) :=
  erdos_234_iff_tendsto_empiricalGapLaw

example : (∃ f : ℝ≥0 → ℝ, Continuous f ∧
    ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < c} (f c)) ↔
    ∃ μ : ProbabilityMeasure ℝ, NullSingletonClass (μ : Measure ℝ) ∧
      Tendsto empiricalGapLaw atTop (𝓝 μ) := erdos_234_iff_tendsto_empiricalGapLaw

variable {f : ℝ≥0 → ℝ} (hc : Continuous f)
  (hf : ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < c} (f c))
include hc hf

example : ∃ μ : ProbabilityMeasure ℝ, NullSingletonClass (μ : Measure ℝ) ∧
    Tendsto empiricalGapLaw atTop (𝓝 μ) ∧ ∀ x : ℝ, (μ : Measure ℝ).real (Iio x) = f x.toNNReal :=
  exists_tendsto_empiricalGapLaw_of_gapDistribution hc hf

/-- Check the strict-threshold formula at zero and below the range of the gaps. -/
example : ∃ μ : ProbabilityMeasure ℝ, Tendsto empiricalGapLaw atTop (𝓝 μ) ∧
    (μ : Measure ℝ).real (Iio 0) = 0 ∧ (μ : Measure ℝ).real (Iio (-1)) = 0 := by
  obtain ⟨μ, _, ht, hF⟩ := exists_tendsto_empiricalGapLaw_of_gapDistribution hc hf
  refine ⟨μ, ht, ?_, ?_⟩
  · simpa [gapDistribution_zero hf] using hF 0
  · simpa [Real.toNNReal_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num), gapDistribution_zero hf]
      using hF (-1)

/-- Even the closed half-line at zero has zero mass in every subsequential limit. -/
example {μ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Iic 0) = 0 := by
  simpa [gapDistribution_zero hf] using
    (measure_halfLines_of_gapDistribution hc hf hφ.tendsto_atTop hμ 0).2

#print axioms ErdosSwarm.Erdos5.tendsto_empiricalGapLaw_real_Iio_of_hasDensity
#print axioms ErdosSwarm.Erdos5.measure_halfLines_of_gapDistribution
#print axioms ErdosSwarm.Erdos5.exists_tendsto_empiricalGapLaw_of_gapDistribution
#print axioms ErdosSwarm.Erdos5.erdos_234_iff_tendsto_empiricalGapLaw
