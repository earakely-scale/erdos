import ErdosSwarm.Erdos5Normalization
import ErdosSwarm.Erdos5WeakDensity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Erdős #5/#234: prime-log and index-log empirical gap laws have the same weak limits

Sample the indices `n ≤ N` uniformly and record the gap divided by `log p_n` instead of
`log n`. The ratio `log n / log p_n` tends to one, so off a fixed initial block the two
normalized gaps differ by at most `η` times the index-log gap. The uniform tail bound for the
index-log laws then makes the fraction of indices with discrepancy at least `δ` small. Hence
the Lévy–Prokhorov distance between the two empirical laws tends to zero, and that metric
gives the weak topology on probability measures on `ℝ`.
-/

open Filter MeasureTheory Set Metric
open scoped Classical ENNReal Topology

namespace ErdosSwarm.Erdos5

/-- The law of the prime-log normalized gap at a uniformly sampled index in `{0, …, N}`. -/
noncomputable def empiricalPrimeNormalizedGapLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((PMF.uniformOfFinset (Finset.range (N + 1)) (by simp)).map
    primeNormalizedGap).toMeasure, inferInstance⟩

/-- The mass of a measurable set counts indices `n ≤ N` with `primeNormalizedGap n` in it. -/
theorem empiricalPrimeNormalizedGapLaw_apply (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (empiricalPrimeNormalizedGapLaw N : Measure ℝ) s = ENNReal.ofReal
      ((((Finset.range (N + 1)).filter fun n => primeNormalizedGap n ∈ s).card : ℝ) /
        (N + 1)) := by
  have hm : Measurable primeNormalizedGap := measurable_of_countable _
  change ((PMF.uniformOfFinset _ _).map _).toMeasure _ = _
  rw [PMF.toMeasure_map_apply _ _ _ hm hs, PMF.toMeasure_uniformOfFinset_apply _ _ (hm hs)]
  simp [ENNReal.ofReal_div_of_pos (show (0 : ℝ) < N + 1 by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one]

/-- For `n ≥ 2` the prime-log gap is the index-log gap times `log n / log p_n`. -/
theorem primeNormalizedGap_eq_mul {n : ℕ} (hn : 2 ≤ n) :
    primeNormalizedGap n = _root_.Erdos5.normalizedGap n *
      (Real.log n / Real.log (Nat.nth Nat.Prime n : ℝ)) := by
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  rw [primeNormalizedGap, _root_.Erdos5.normalizedGap, div_mul_div_comm,
    mul_comm (Real.log (n : ℝ)), mul_div_mul_right _ _ hl.ne']

/-- The ratio `log n / log p_n` tends to one. -/
theorem tendsto_log_div_log_nth_prime :
    Tendsto (fun n : ℕ => Real.log n / Real.log (Nat.nth Nat.Prime n : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_log_nth_prime_div_log.inv₀ one_ne_zero
  simpa only [inv_div, inv_one] using h

/-- For each `δ > 0`, eventually at most a `δ` fraction of the indices `n ≤ N` have
discrepancy at least `δ` between the two normalizations. -/
theorem eventually_card_discrepancy_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N + 1)).filter fun n =>
        δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|).card : ℝ) ≤ δ * (N + 1) := by
  obtain ⟨B, hB, htail⟩ := empiricalGapLaw_tail_bound
  set T : ℝ := 2 * B / δ with hT
  have hTpos : 0 < T := by positivity
  set η : ℝ := δ / (2 * T) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 tendsto_log_div_log_nth_prime η hηpos
  set n₀ := max n₁ 2
  -- pointwise: a bad index past `n₀` has a large index-log gap
  have hbad : ∀ n, n₀ ≤ n → δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n| →
      _root_.Erdos5.normalizedGap n ∉ Icc 0 T := by
    intro n hn hδn hmem
    have h2 : 2 ≤ n := (le_max_right _ _).trans hn
    have hx := _root_.Erdos5.normalizedGap_nonneg n
    have hd := hn₁ n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq] at hd
    rw [primeNormalizedGap_eq_mul h2, ← mul_sub_one, abs_mul, abs_of_nonneg hx] at hδn
    have : δ ≤ T * η := hδn.trans (mul_le_mul hmem.2 hd.le (abs_nonneg _) hTpos.le)
    rw [hη, mul_div_assoc', mul_comm 2 T, mul_div_mul_left δ 2 hTpos.ne'] at this
    linarith
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * n₀ / δ))] with N hN
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  -- the tail count
  have htc : (((Finset.range (N + 1)).filter fun n =>
      _root_.Erdos5.normalizedGap n ∈ (Icc 0 T)ᶜ).card : ℝ) ≤ δ / 2 * (N + 1) := by
    have h := htail N T hTpos
    rw [empiricalGapLaw_apply N measurableSet_Icc.compl,
      ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_iff₀ hN1] at h
    have e : B / T * (N + 1) = δ / 2 * (N + 1) := by
      rw [hT, div_div_eq_mul_div, mul_comm B δ, mul_div_mul_right δ 2 hB.ne']
    refine Eq.trans_le ?_ (h.trans e.le)
    congr!
  -- the initial block
  have hic : (((Finset.range (N + 1)).filter fun n => n < n₀).card : ℝ) ≤ δ / 2 * (N + 1) := by
    have h1 : ((Finset.range (N + 1)).filter fun n => n < n₀).card ≤ n₀ := by
      calc _ ≤ (Finset.range n₀).card := Finset.card_le_card (fun n hn => by
              simp only [Finset.mem_filter] at hn; simpa using hn.2)
        _ = n₀ := Finset.card_range _
    have h2 : 2 * (n₀ : ℝ) / δ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    rw [div_le_iff₀ hδ] at h2
    calc (_ : ℝ) ≤ n₀ := by exact_mod_cast h1
      _ ≤ δ / 2 * (N + 1) := by nlinarith
  have hsub : ((Finset.range (N + 1)).filter fun n =>
      δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|) ⊆
      ((Finset.range (N + 1)).filter fun n => n < n₀) ∪
        ((Finset.range (N + 1)).filter fun n =>
          _root_.Erdos5.normalizedGap n ∈ (Icc 0 T)ᶜ) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases h : n < n₀
    · exact Or.inl ⟨hn.1, h⟩
    · exact Or.inr ⟨hn.1, hbad n (not_lt.1 h) hn.2⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : (((Finset.range (N + 1)).filter fun n =>
      δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|).card : ℝ) ≤
      (((Finset.range (N + 1)).filter fun n => n < n₀).card : ℝ) +
        (((Finset.range (N + 1)).filter fun n =>
          _root_.Erdos5.normalizedGap n ∈ (Icc 0 T)ᶜ).card : ℝ) := by
    exact_mod_cast hc
  linarith

/-- A `δ` bound on the fraction of discrepant indices bounds the Lévy–Prokhorov distance. -/
theorem levyProkhorovDist_empiricalLaws_le {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hcard : (((Finset.range (N + 1)).filter fun n =>
        δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|).card : ℝ) ≤ δ * (N + 1)) :
    levyProkhorovDist (empiricalGapLaw N : Measure ℝ)
      (empiricalPrimeNormalizedGapLaw N : Measure ℝ) ≤ δ := by
  apply levyProkhorovDist_le_of_forall_le _ _ hδ.le
  intro ε S hε hS
  have hε0 : 0 < ε := hδ.trans hε
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  rw [empiricalGapLaw_apply N hS,
    empiricalPrimeNormalizedGapLaw_apply N isOpen_thickening.measurableSet]
  have hsub : ((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ S) ⊆
      ((Finset.range (N + 1)).filter fun n => primeNormalizedGap n ∈ thickening ε S) ∪
      ((Finset.range (N + 1)).filter fun n =>
        δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    by_cases h : δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|
    · exact Or.inr ⟨hn.1, h⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      rw [mem_thickening_iff]
      exact ⟨_, hn.2, by rw [Real.dist_eq]; exact (not_le.1 h).trans hε⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hc' : (((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ S).card : ℝ)
      ≤ (((Finset.range (N + 1)).filter fun n => primeNormalizedGap n ∈ thickening ε S).card : ℝ) +
        (((Finset.range (N + 1)).filter fun n =>
          δ ≤ |primeNormalizedGap n - _root_.Erdos5.normalizedGap n|).card : ℝ) := by
    exact_mod_cast hc
  have hδε : δ * (N + 1) ≤ ε * (N + 1) := mul_le_mul_of_nonneg_right hε.le hN1.le
  rw [← ENNReal.ofReal_add (by positivity) hε0.le]
  apply ENNReal.ofReal_le_ofReal
  rw [div_add' _ _ _ hN1.ne', div_le_div_iff_of_pos_right hN1]
  linarith

/-- The Lévy–Prokhorov distance between the two empirical laws tends to zero. -/
theorem tendsto_levyProkhorovDist_empiricalLaws :
    Tendsto (fun N => levyProkhorovDist (empiricalGapLaw N : Measure ℝ)
      (empiricalPrimeNormalizedGapLaw N : Measure ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_card_discrepancy_le (half_pos hε)] with N hN
  have h0 : 0 ≤ levyProkhorovDist (empiricalGapLaw N : Measure ℝ)
      (empiricalPrimeNormalizedGapLaw N : Measure ℝ) := ENNReal.toReal_nonneg
  have h1 := levyProkhorovDist_empiricalLaws_le (half_pos hε) hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- Along any sequence of prefix lengths tending to infinity, the prime-log and the index-log
empirical laws have the same weak limits. -/
theorem tendsto_empiricalPrimeNormalizedGapLaw_comp_iff {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {μ : ProbabilityMeasure ℝ} :
    Tendsto (fun k => empiricalPrimeNormalizedGapLaw (φ k)) atTop (𝓝 μ) ↔
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  have hd : Tendsto (fun k => dist (e (empiricalGapLaw (φ k)))
      (e (empiricalPrimeNormalizedGapLaw (φ k)))) atTop (𝓝 0) :=
    (tendsto_levyProkhorovDist_empiricalLaws.comp hφ).congr fun k =>
      (LevyProkhorov.dist_probabilityMeasure_def _ _).symm
  rw [e.isInducing.tendsto_nhds_iff, e.isInducing.tendsto_nhds_iff]
  exact (tendsto_iff_of_dist hd).symm

/-- The full sequences of laws have the same weak limits. -/
theorem tendsto_empiricalPrimeNormalizedGapLaw_iff {μ : ProbabilityMeasure ℝ} :
    Tendsto empiricalPrimeNormalizedGapLaw atTop (𝓝 μ) ↔
      Tendsto empiricalGapLaw atTop (𝓝 μ) :=
  tendsto_empiricalPrimeNormalizedGapLaw_comp_iff tendsto_id

/-- The prime-log law at `N` samples exactly the indices counted by the partial density at
`N + 1`. -/
theorem empiricalPrimeNormalizedGapLaw_real_eq_partialDensity (N : ℕ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (empiricalPrimeNormalizedGapLaw N : Measure ℝ).real s =
      {n : ℕ | primeNormalizedGap n ∈ s}.partialDensity univ (N + 1) := by
  rw [measureReal_def, empiricalPrimeNormalizedGapLaw_apply N hs,
    ENNReal.toReal_ofReal (by positivity), partialDensity_univ_eq]
  simp

/-- If the index-log laws converge to `μ`, the indices whose prime-log gap lies in a measurable
`μ`-continuity set have natural density equal to its `μ`-mass. -/
theorem hasDensity_primeNormalizedGap_mem_of_tendsto {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto empiricalGapLaw atTop (𝓝 μ)) {s : Set ℝ} (hs : MeasurableSet s)
    (hbd : (μ : Measure ℝ) (frontier s) = 0) :
    HasDensity {n : ℕ | primeNormalizedGap n ∈ s} ((μ : Measure ℝ).real s) := by
  unfold HasDensity
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_empiricalPrimeNormalizedGapLaw_iff.2 hμ) hbd
  exact ((ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) s)).comp h).congr fun N =>
    empiricalPrimeNormalizedGapLaw_real_eq_partialDensity N hs

/-- At `n = 0` the two normalizations differ: `log 0 = 0` while `log p_0 = log 2 > 0`. -/
theorem primeNormalizedGap_zero : primeNormalizedGap 0 = 1 / Real.log 2 := by
  simp [primeNormalizedGap, primeGap_zero, Nat.nth_prime_zero_eq_two]

/-- The index-log law at `N = 0` is the point mass at `0`. -/
theorem empiricalGapLaw_zero_apply_zero : (empiricalGapLaw 0 : Measure ℝ) {0} = 1 := by
  have hx : _root_.Erdos5.normalizedGap 0 = 0 := by simp [_root_.Erdos5.normalizedGap]
  rw [empiricalGapLaw_apply 0 (measurableSet_singleton 0)]
  simp [Finset.filter_singleton, hx]

/-- The prime-log law at `N = 0` gives no mass to `0`. -/
theorem empiricalPrimeNormalizedGapLaw_zero_apply_zero :
    (empiricalPrimeNormalizedGapLaw 0 : Measure ℝ) {0} = 0 := by
  rw [empiricalPrimeNormalizedGapLaw_apply 0 (measurableSet_singleton 0)]
  have h : primeNormalizedGap 0 ≠ 0 := by
    rw [primeNormalizedGap_zero]
    exact (div_pos one_pos (Real.log_pos one_lt_two)).ne'
  simp [h]

/-- The two laws differ at `N = 0`. -/
theorem empiricalPrimeNormalizedGapLaw_zero_ne :
    empiricalPrimeNormalizedGapLaw 0 ≠ empiricalGapLaw 0 := by
  intro h
  have h1 := empiricalPrimeNormalizedGapLaw_zero_apply_zero
  rw [h, empiricalGapLaw_zero_apply_zero] at h1
  exact one_ne_zero h1

end ErdosSwarm.Erdos5
