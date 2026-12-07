import ErdosSwarm

/-! Root-import checks for natural densities obtained from a weak limit of the empirical laws. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped NNReal Topology

example (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalGapLaw N : Measure ℝ).real s =
      {n : ℕ | _root_.Erdos5.normalizedGap n ∈ s}.partialDensity univ (N + 1) :=
  empiricalGapLaw_real_eq_partialDensity N hs

/-- At zero the empirical law already has an observation and the unshifted prefix is empty. -/
example : (empiricalGapLaw 0 : Measure ℝ).real univ = 1 ∧
    (univ : Set ℕ).partialDensity univ 0 = 0 := by
  simp [partialDensity_univ_eq]

variable {μ : ProbabilityMeasure ℝ} (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ))
include hμ

example {s : Set ℝ} (hs : MeasurableSet s) (hbd : (μ : Measure ℝ) (frontier s) = 0) :
    HasDensity {n : ℕ | _root_.Erdos5.normalizedGap n ∈ s} ((μ : Measure ℝ).real s) :=
  hasDensity_normalizedGap_mem_of_tendsto hμ hs hbd

example {c : ℝ} (hc : (μ : Measure ℝ) {c} = 0) :
    HasDensity {n : ℕ | primeGap n / Real.log n < c} ((μ : Measure ℝ).real (Iio c)) :=
  hasDensity_normalizedGap_lt_of_tendsto hμ hc

/-- At the threshold zero the strict gap inequality selects no indices. -/
example (h₀ : (μ : Measure ℝ) {0} = 0) : (μ : Measure ℝ).real (Iio 0) = 0 := by
  have h := hasDensity_normalizedGap_lt_of_tendsto hμ h₀
  have hempty : {n : ℕ | _root_.Erdos5.normalizedGap n < 0} = ∅ := by
    ext n
    simp [not_lt_of_ge (_root_.Erdos5.normalizedGap_nonneg n)]
  rw [hempty] at h
  exact tendsto_nhds_unique h Set.HasDensity.empty

/-- Only the two endpoints of the half-open interval need to have zero mass. -/
example (h₁ : (μ : Measure ℝ) {1} = 0) (h₂ : (μ : Measure ℝ) {2} = 0) :
    HasDensity {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Ico 1 2}
      ((μ : Measure ℝ).real (Ico 1 2)) := by
  apply hasDensity_normalizedGap_mem_of_tendsto hμ measurableSet_Ico
  rw [frontier_Ico (show (1 : ℝ) < 2 by norm_num)]
  simpa only [singleton_union] using measure_union_null h₁ h₂

example [NullSingletonClass (μ : Measure ℝ)] :
    Continuous (fun c : ℝ≥0 => (μ : Measure ℝ).real (Iio (c : ℝ))) ∧
      ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < c}
        ((μ : Measure ℝ).real (Iio (c : ℝ))) :=
  ⟨(continuous_measureReal_Iio μ).comp continuous_subtype_val,
    fun c => hasDensity_normalizedGap_lt_of_tendsto (c := (c : ℝ)) hμ (measure_singleton _)⟩

example [NullSingletonClass (μ : Measure ℝ)] : type_of% @_root_.Erdos234.erdos_234 :=
  erdos_234_of_tendsto_empiricalGapLaw hμ

#print axioms ErdosSwarm.Erdos5.empiricalGapLaw_real_eq_partialDensity
#print axioms ErdosSwarm.Erdos5.hasDensity_normalizedGap_mem_of_tendsto
#print axioms ErdosSwarm.Erdos5.hasDensity_normalizedGap_lt_of_tendsto
#print axioms ErdosSwarm.Erdos5.continuous_measureReal_Iio
#print axioms ErdosSwarm.Erdos5.erdos_234_of_tendsto_empiricalGapLaw
