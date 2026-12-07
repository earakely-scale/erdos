import ErdosSwarm.Erdos5Mean
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Distributions.Uniform

/-!
# Empirical distributions of normalized prime gaps

Give the first `N + 1` gap indices equal weight. The uniform upper bound for their mean
controls the fraction of gaps above any positive threshold. Prokhorov's theorem then gives
weak subsequential limits in the space of probability measures on the real line.
-/

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace ErdosSwarm.Erdos5

/-- The law of the normalized gap at a uniformly sampled index in `{0, …, N}`. -/
noncomputable def empiricalGapLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((PMF.uniformOfFinset (Finset.range (N + 1)) (by simp)).map
    _root_.Erdos5.normalizedGap).toMeasure, inferInstance⟩

/-- The mass of a measurable set counts indices, including repetitions of the same gap. -/
theorem empiricalGapLaw_apply (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalGapLaw N : Measure ℝ) s = ENNReal.ofReal
      ((((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ s).card : ℝ) /
        (N + 1)) := by
  have hm : Measurable _root_.Erdos5.normalizedGap := measurable_of_countable _
  change ((PMF.uniformOfFinset _ _).map _).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ hm hs, PMF.toMeasure_uniformOfFinset_apply _ _ (hm hs)]
  simp [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < N + 1 by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one]

/-- A single first-moment bound controls the tails of every empirical law. -/
theorem empiricalGapLaw_tail_bound :
    ∃ B > (0 : ℝ), ∀ N : ℕ, ∀ T > (0 : ℝ),
      (empiricalGapLaw N : Measure ℝ) (Icc 0 T)ᶜ ≤ ENNReal.ofReal (B / T) := by
  obtain ⟨_, _, b, _, hb⟩ := eventually_normalizedGapMean_bounds
  have hbd : atTop.IsBoundedUnder (· ≤ ·) normalizedGapMean :=
    ⟨b, hb.mono fun _ h => h.2⟩
  obtain ⟨M, hM⟩ := hbd.bddAbove_range
  refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun N T hT => ?_⟩
  rw [empiricalGapLaw_apply N measurableSet_Icc.compl]
  apply ENNReal.ofReal_le_ofReal
  have hN : (0 : ℝ) < N + 1 := by positivity
  apply (div_le_div_iff₀ hN hT).2
  have hmean : normalizedGapMean (N + 1) ≤ max M 1 :=
    (hM (mem_range_self (N + 1))).trans (le_max_left _ _)
  rw [normalizedGapMean, Nat.cast_add_one, div_le_iff₀ hN] at hmean
  apply le_trans ?_ hmean
  rw [← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ _root_.Erdos5.normalizedGap T ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => _root_.Erdos5.normalizedGap_nonneg n))
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact le_of_not_ge fun h => hn.2 ⟨_root_.Erdos5.normalizedGap_nonneg n, h⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact hn.1

/-- Uniform tightness of the empirical distributions of normalized gaps. -/
theorem isTightMeasureSet_empiricalGapLaw :
    IsTightMeasureSet (Set.range fun N => (empiricalGapLaw N : Measure ℝ)) := by
  obtain ⟨B, hB, htail⟩ := empiricalGapLaw_tail_bound
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hδr : 0 < (δ : ℝ) := by exact_mod_cast (ENNReal.coe_pos.mp hδ)
  refine ⟨Icc 0 (B / δ), isCompact_Icc, ?_⟩
  rintro _ ⟨N, rfl⟩
  apply (htail N _ (div_pos hB hδr)).trans
  rw [show B / (B / δ) = (δ : ℝ) by field_simp]
  simpa using hδε.le

/-- The range has compact closure in the topology of weak convergence. -/
theorem isCompact_closure_range_empiricalGapLaw :
    IsCompact (closure (Set.range empiricalGapLaw)) := by
  apply isCompact_closure_of_isTightMeasureSet
  convert isTightMeasureSet_empiricalGapLaw using 1
  ext μ
  simp

/-- From any sequence of prefix lengths one can extract weakly convergent empirical laws. -/
theorem exists_tendsto_empiricalGapLaw_subseq (φ : ℕ → ℕ) :
    ∃ (μ : ProbabilityMeasure ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun k => empiricalGapLaw (φ (ψ k))) atTop (𝓝 μ) := by
  obtain ⟨μ, _, ψ, hψ, hlim⟩ := isCompact_closure_range_empiricalGapLaw.tendsto_subseq
    (x := fun k => empiricalGapLaw (φ k)) (fun k => subset_closure (mem_range_self (φ k)))
  exact ⟨μ, ψ, hψ, hlim⟩

end ErdosSwarm.Erdos5
