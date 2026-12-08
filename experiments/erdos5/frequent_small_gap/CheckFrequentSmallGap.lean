import ErdosSwarm

/-! Root-import checks for the small-gap limit point from a sieve bound and frequently small
prefix means. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace CheckFrequentSmallGap

open ErdosSwarm.Erdos5

/-- The general implication, over FC's `limitPointSet`, with the hypotheses written out. -/
example (K : ℝ≥0) (hK : SieveBound K) (M : ℝ)
    (hM : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ M - 1 / (4 * (K : ℝ)) :=
  exists_mem_limitPointSet_le_of_frequently hK hM

/-- The frequent form of the lower-bound step, for a single `M`. -/
example (K : ℝ≥0) (hK : SieveBound K) (M c : ℝ)
    (hM : ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M)
    (hc : ∀ x ∈ _root_.Erdos5.limitPointSet, c ≤ x) : c + 1 / (4 * K) ≤ M :=
  add_inv_four_mul_le_of_frequently hK hM hc

/-- The case `M = 1`: a limit point at most `1 - 1 / (4K)`. -/
example (K : ℝ≥0) (hK : SieveBound K)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 1 - 1 / (4 * (K : ℝ)) :=
  exists_mem_limitPointSet_le_one_sub_of_frequently hK h1

/-- The case `M = 1`, strict form: a limit point below `1`. -/
example (K : ℝ≥0) (hK : SieveBound K)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x < 1 :=
  exists_mem_limitPointSet_lt_one_of_frequently hK h1

/-- `K = 3` gives `11 / 12`, through the exported theorem and directly from the general one. -/
example (hK : SieveBound 3)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 11 / 12 :=
  exists_mem_limitPointSet_le_eleven_twelfths hK h1

example (hK : SieveBound 3)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 11 / 12 := by
  obtain ⟨x, hx, hle⟩ := exists_mem_limitPointSet_le_of_frequently hK h1
  exact ⟨x, hx, by norm_num at hle; linarith⟩

open scoped Classical in
/-- The `N - 1` / `N` convention: for `N > 0` the law indexed by `N - 1` counts the first `N`
gap indices `0, …, N - 1`, each with weight `1 / N`. -/
example (N : ℕ) (hN : 0 < N) (s : Set ℝ) (hs : MeasurableSet s) :
    (empiricalGapLaw (N - 1) : Measure ℝ) s = ENNReal.ofReal
      ((((Finset.range N).filter fun n => _root_.Erdos5.normalizedGap n ∈ s).card : ℝ) / N) := by
  rw [empiricalGapLaw_apply _ hs, ← Nat.cast_add_one, Nat.sub_add_cancel hN]

/-- The same convention for the truncated first moment, which is what the proof uses. -/
example (N : ℕ) (hN : 0 < N) (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x R) ∂(empiricalGapLaw (N - 1) : Measure ℝ) ≤
      ENNReal.ofReal (normalizedGapMean N) :=
  lintegral_min_empiricalGapLaw_pred_le hN R

/-- At `N = 1` the prefix mean is the gap at index `0`, and the law indexed by `0` sees only it. -/
example : normalizedGapMean 1 = _root_.Erdos5.normalizedGap 0 := by
  simp [normalizedGapMean]

example (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x R) ∂(empiricalGapLaw (1 - 1) : Measure ℝ) ≤
      ENNReal.ofReal (_root_.Erdos5.normalizedGap 0) := by
  have h := lintegral_min_empiricalGapLaw_pred_le Nat.one_pos R
  simpa [normalizedGapMean] using h

/-- `N = 0` is excluded: the empty prefix mean is `0` by the division convention. -/
example : normalizedGapMean 0 = 0 := by
  simp [normalizedGapMean]

/-- An eventual bound implies the frequent hypothesis, so the frequent form generalizes the
accepted eventual one. -/
example (M : ℝ) (hM : ∀ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M) :
    ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M + ε :=
  fun _ hε => (hM.mono fun _ h => by linarith).frequently

/-- In particular, the prime number theorem gives the `M = 1` hypothesis. -/
example (hpnt : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε := fun ε hε =>
  (((tendsto_normalizedGapMean_iff 1).mpr hpnt).eventually
    (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))).frequently

/-- The infimum of the limit points is a limit point. -/
example : sInf _root_.Erdos5.limitPointSet ∈ _root_.Erdos5.limitPointSet :=
  sInf_limitPointSet_mem

end CheckFrequentSmallGap

#print axioms ErdosSwarm.Erdos5.lintegral_min_empiricalGapLaw_pred_le
#print axioms ErdosSwarm.Erdos5.exists_tendsto_lintegral_min_le_of_frequently
#print axioms ErdosSwarm.Erdos5.add_inv_four_mul_le_of_frequently
#print axioms ErdosSwarm.Erdos5.sInf_limitPointSet_mem
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_le_of_frequently
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_le_one_sub_of_frequently
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_lt_one_of_frequently
#print axioms ErdosSwarm.Erdos5.exists_mem_limitPointSet_le_eleven_twelfths
