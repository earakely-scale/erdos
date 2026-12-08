import ErdosSwarm.Erdos5GapDistribution
import ErdosSwarm.Erdos5WeakDensity

/-!
# A probability-law characterization of Erdős #234

A continuous witness to the strict-threshold densities determines the mass of both half-lines
at every real threshold. Relative compactness of the empirical laws then gives convergence of
the whole sequence to the unique law with those masses. Its singleton masses vanish.
-/

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ErdosSwarm.Erdos5

variable {f : ℝ≥0 → ℝ}

/-- The strict-threshold probabilities converge at every real threshold under the density
hypothesis, including negative thresholds, since all normalized gaps are nonnegative. -/
theorem tendsto_empiricalGapLaw_real_Iio_of_hasDensity
    (hf : ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < c} (f c)) (x : ℝ) :
    Tendsto (fun N => (empiricalGapLaw N : Measure ℝ).real (Iio x)) atTop (𝓝 (f x.toNNReal)) := by
  have hd : HasDensity {n : ℕ | _root_.Erdos5.normalizedGap n ∈ Iio x} (f x.toNNReal) := by
    convert hf x.toNNReal using 1
    ext n
    change _root_.Erdos5.normalizedGap n < x ↔
      _root_.Erdos5.normalizedGap n < (x.toNNReal : ℝ)
    simp [Real.coe_toNNReal', not_lt_of_ge (_root_.Erdos5.normalizedGap_nonneg n)]
  exact ((tendsto_add_atTop_iff_nat 1).2 hd).congr fun N =>
    (empiricalGapLaw_real_eq_partialDensity N measurableSet_Iio).symm

/-- Every subsequential weak limit has the prescribed mass on the open and closed lower
half-lines. Continuity from the left and from the right removes any possible gap between them. -/
theorem measure_halfLines_of_gapDistribution
    (hc : Continuous f)
    (hf : ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < c} (f c))
    {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ} (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) (x : ℝ) :
    (μ : Measure ℝ) (Iio x) = ENNReal.ofReal (f x.toNNReal) ∧
      (μ : Measure ℝ) (Iic x) = ENNReal.ofReal (f x.toNNReal) := by
  let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (f y.toNNReal)
  have hF : Continuous F := ENNReal.continuous_ofReal.comp (hc.comp continuous_real_toNNReal)
  have ht (y : ℝ) : Tendsto (fun k => (empiricalGapLaw (φ k) : Measure ℝ) (Iio y))
      atTop (𝓝 (F y)) := by
    have h := ENNReal.tendsto_ofReal ((tendsto_empiricalGapLaw_real_Iio_of_hasDensity hf y).comp hφ)
    exact h.congr fun k => ofReal_measureReal (measure_ne_top _ _)
  have hopen (y : ℝ) : (μ : Measure ℝ) (Iio y) ≤ F y := by
    exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_Iio).trans_eq
      (ht y).liminf_eq
  have hclosed (y : ℝ) : F y ≤ (μ : Measure ℝ) (Iic y) := by
    calc F y = atTop.limsup (fun k => (empiricalGapLaw (φ k) : Measure ℝ) (Iio y)) :=
            (ht y).limsup_eq.symm
      _ ≤ atTop.limsup (fun k => (empiricalGapLaw (φ k) : Measure ℝ) (Iic y)) :=
            limsup_le_limsup (Eventually.of_forall fun _ => measure_mono Iio_subset_Iic_self)
      _ ≤ (μ : Measure ℝ) (Iic y) :=
            ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ isClosed_Iic
  constructor
  · refine le_antisymm (hopen x) (le_of_tendsto (hF.continuousWithinAt (s := Iio x)) ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using
      (hclosed y).trans (measure_mono (Iic_subset_Iio.mpr hy))
  · refine le_antisymm (ge_of_tendsto (hF.continuousWithinAt (s := Ioi x)) ?_) (hclosed x)
    filter_upwards [self_mem_nhdsWithin] with y hy using
      (measure_mono (Iic_subset_Iio.mpr hy)).trans (hopen y)

/-- A continuous threshold-density witness gives an atomless full-sequence weak limit and
identifies all of its strict-threshold probabilities. -/
theorem exists_tendsto_empiricalGapLaw_of_gapDistribution
    (hc : Continuous f)
    (hf : ∀ c : ℝ≥0, HasDensity {n : ℕ | primeGap n / Real.log n < c} (f c)) :
    ∃ μ : ProbabilityMeasure ℝ, NullSingletonClass (μ : Measure ℝ) ∧
      Tendsto empiricalGapLaw atTop (𝓝 μ) ∧ ∀ x : ℝ, (μ : Measure ℝ).real (Iio x) = f x.toNNReal := by
  obtain ⟨μ, φ, hφ, hμ⟩ := exists_tendsto_empiricalGapLaw_subseq id
  have hm := measure_halfLines_of_gapDistribution hc hf hφ.tendsto_atTop hμ
  refine ⟨μ, ⟨fun x => ?_⟩, ?_, fun x => ?_⟩
  · rw [← Iic_sdiff_Iio_same, measure_sdiff Iio_subset_Iic_self measurableSet_Iio.nullMeasurableSet
      (measure_ne_top _ _), (hm x).1, (hm x).2, tsub_self]
  · apply isCompact_closure_range_empiricalGapLaw.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun N => subset_closure (mem_range_self N))
    intro ν _ hν
    obtain ⟨ψ, hψ, hlim⟩ := hν.tendsto_subseq
    have hn := measure_halfLines_of_gapDistribution hc hf hψ.tendsto_atTop hlim
    exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_Iic _ _ fun x =>
      (hn x).2.trans (hm x).2.symm)
  · have hnonneg := gapDistribution_monotone hf (show 0 ≤ x.toNNReal from bot_le)
    rw [gapDistribution_zero hf] at hnonneg
    rw [measureReal_def, (hm x).1, ENNReal.toReal_ofReal hnonneg]

/-- The Formal Conjectures statement of Erdős #234 is equivalent to weak convergence of the
empirical normalized prime-gap laws to an atomless probability law. -/
theorem erdos_234_iff_tendsto_empiricalGapLaw :
    (type_of% @_root_.Erdos234.erdos_234) ↔ ∃ μ : ProbabilityMeasure ℝ,
      NullSingletonClass (μ : Measure ℝ) ∧ Tendsto empiricalGapLaw atTop (𝓝 μ) := by
  constructor
  · rintro ⟨f, hc, hf⟩
    obtain ⟨μ, ha, ht, _⟩ := exists_tendsto_empiricalGapLaw_of_gapDistribution hc hf
    exact ⟨μ, ha, ht⟩
  · rintro ⟨μ, ha, ht⟩
    exact erdos_234_of_tendsto_empiricalGapLaw ht

end ErdosSwarm.Erdos5
