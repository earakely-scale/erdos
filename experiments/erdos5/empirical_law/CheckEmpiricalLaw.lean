import ErdosSwarm

/-! Root-import checks for the empirical distributions of normalized prime gaps. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped Classical ENNReal Topology

example (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalGapLaw N : Measure ℝ) s = ENNReal.ofReal
      ((((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ s).card : ℝ) /
        (N + 1)) :=
  empiricalGapLaw_apply N hs

example : IsTightMeasureSet (Set.range fun N => (empiricalGapLaw N : Measure ℝ)) :=
  isTightMeasureSet_empiricalGapLaw

example : IsCompact (closure (Set.range empiricalGapLaw)) :=
  isCompact_closure_range_empiricalGapLaw

example (φ : ℕ → ℕ) (_hφ : StrictMono φ) :
    ∃ (μ : ProbabilityMeasure ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun k => empiricalGapLaw (φ (ψ k))) atTop (𝓝 μ) :=
  exists_tendsto_empiricalGapLaw_subseq φ

-- The first two indices both contribute the value zero in FC's normalization.
private lemma first_gaps :
    _root_.Erdos5.normalizedGap 0 = 0 ∧ _root_.Erdos5.normalizedGap 1 = 0 := by
  simp [_root_.Erdos5.normalizedGap]

example : (empiricalGapLaw 0 : Measure ℝ) {0} = 1 := by
  rw [empiricalGapLaw_apply 0 (measurableSet_singleton _)]
  simp [Finset.filter_singleton, first_gaps.1]

example : (empiricalGapLaw 1 : Measure ℝ) {0} = 1 := by
  rw [empiricalGapLaw_apply 1 (measurableSet_singleton _),
    show Finset.range (1 + 1) = {0, 1} by decide]
  norm_num [Finset.filter_insert, Finset.filter_singleton, first_gaps.1, first_gaps.2]

-- Index two contributes a positive gap, so the repeated zero now has weight two thirds.
example : (empiricalGapLaw 2 : Measure ℝ) {0} = ENNReal.ofReal (2 / 3) := by
  rw [empiricalGapLaw_apply 2 (measurableSet_singleton _),
    show Finset.range (2 + 1) = {0, 1, 2} by decide]
  have hgap : _root_.Erdos5.normalizedGap 2 ≠ 0 := by
    rw [_root_.Erdos5.normalizedGap, primeGap_two]
    positivity
  norm_num [Finset.filter_insert, Finset.filter_singleton, first_gaps.1, first_gaps.2, hgap]

#print axioms ErdosSwarm.Erdos5.empiricalGapLaw_apply
#print axioms ErdosSwarm.Erdos5.empiricalGapLaw_tail_bound
#print axioms ErdosSwarm.Erdos5.isTightMeasureSet_empiricalGapLaw
#print axioms ErdosSwarm.Erdos5.isCompact_closure_range_empiricalGapLaw
#print axioms ErdosSwarm.Erdos5.exists_tendsto_empiricalGapLaw_subseq
