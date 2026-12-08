import ErdosSwarm

/-! Root-import checks: the prime-log and index-log empirical gap laws have the same weak
limits along every sequence of prefix lengths tending to infinity. -/

open ErdosSwarm.Erdos5 Filter MeasureTheory Set
open scoped Classical Topology

/-- The prime-log law samples `primeGap n / log p_n` at a uniform index `n ≤ N`. -/
example (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalPrimeNormalizedGapLaw N : Measure ℝ) s = ENNReal.ofReal
      ((((Finset.range (N + 1)).filter fun n =>
        (primeGap n : ℝ) / Real.log (Nat.nth Nat.Prime n : ℝ) ∈ s).card : ℝ) / (N + 1)) :=
  empiricalPrimeNormalizedGapLaw_apply N hs

/-- The same count as a partial natural density. -/
example (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalPrimeNormalizedGapLaw N : Measure ℝ).real s =
      {n : ℕ | primeNormalizedGap n ∈ s}.partialDensity univ (N + 1) :=
  empiricalPrimeNormalizedGapLaw_real_eq_partialDensity N hs

/-- The exact subsequence equivalence. -/
example : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ μ : ProbabilityMeasure ℝ,
    (Tendsto (fun k => empiricalPrimeNormalizedGapLaw (φ k)) atTop (𝓝 μ) ↔
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :=
  fun _ hφ _ => tendsto_empiricalPrimeNormalizedGapLaw_comp_iff hφ

/-- Transfer along `φ k = k + 2`. -/
example (μ : ProbabilityMeasure ℝ)
    (h : Tendsto (fun k => empiricalGapLaw (k + 2)) atTop (𝓝 μ)) :
    Tendsto (fun k => empiricalPrimeNormalizedGapLaw (k + 2)) atTop (𝓝 μ) :=
  (tendsto_empiricalPrimeNormalizedGapLaw_comp_iff (tendsto_add_atTop_nat 2)).2 h

/-- The full sequences. -/
example (μ : ProbabilityMeasure ℝ) :
    Tendsto empiricalPrimeNormalizedGapLaw atTop (𝓝 μ) ↔ Tendsto empiricalGapLaw atTop (𝓝 μ) :=
  tendsto_empiricalPrimeNormalizedGapLaw_iff

/-- Densities of prime-log gaps at `μ`-continuity sets, when the index-log laws converge. -/
example (μ : ProbabilityMeasure ℝ) (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) {s : Set ℝ}
    (hs : MeasurableSet s) (hbd : (μ : Measure ℝ) (frontier s) = 0) :
    HasDensity {n : ℕ | primeNormalizedGap n ∈ s} ((μ : Measure ℝ).real s) :=
  hasDensity_primeNormalizedGap_mem_of_tendsto hμ hs hbd

/-- A strict threshold `c` with `μ {c} = 0`, written out with `log p_n`. -/
example (μ : ProbabilityMeasure ℝ) (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) {c : ℝ}
    (hc : (μ : Measure ℝ) {c} = 0) :
    HasDensity {n : ℕ | (primeGap n : ℝ) / Real.log (Nat.nth Nat.Prime n : ℝ) < c}
      ((μ : Measure ℝ).real (Iio c)) :=
  hasDensity_primeNormalizedGap_mem_of_tendsto (s := Iio c) hμ measurableSet_Iio
    (by rwa [frontier_Iio])

/-- At `N = 0` the laws are visibly different: `log 0 = 0` gives the index-log gap `0`, while
`log p_0 = log 2` gives the prime-log gap `1 / log 2`. -/
example : primeNormalizedGap 0 = 1 / Real.log 2 ∧ _root_.Erdos5.normalizedGap 0 = 0 :=
  ⟨primeNormalizedGap_zero, by simp [_root_.Erdos5.normalizedGap]⟩

example : (empiricalGapLaw 0 : Measure ℝ) {0} = 1 ∧
    (empiricalPrimeNormalizedGapLaw 0 : Measure ℝ) {0} = 0 :=
  ⟨empiricalGapLaw_zero_apply_zero, empiricalPrimeNormalizedGapLaw_zero_apply_zero⟩

example : empiricalPrimeNormalizedGapLaw 0 ≠ empiricalGapLaw 0 :=
  empiricalPrimeNormalizedGapLaw_zero_ne

/-- The Lévy–Prokhorov distance between the two laws tends to zero. -/
example : Tendsto (fun N => levyProkhorovDist (empiricalGapLaw N : Measure ℝ)
    (empiricalPrimeNormalizedGapLaw N : Measure ℝ)) atTop (𝓝 0) :=
  tendsto_levyProkhorovDist_empiricalLaws

#print axioms tendsto_empiricalPrimeNormalizedGapLaw_comp_iff
#print axioms hasDensity_primeNormalizedGap_mem_of_tendsto
#print axioms empiricalPrimeNormalizedGapLaw_apply
#print axioms empiricalPrimeNormalizedGapLaw_zero_ne
