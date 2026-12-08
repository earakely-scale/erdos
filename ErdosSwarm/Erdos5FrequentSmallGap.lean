import ErdosSwarm.Erdos5SieveSmallGap

/-!
# Erdős #5: a small normalized gap from frequently small prefix means (conditional)

`Erdos5SieveSmallGap` derives a limit point at most `M - 1 / (4K)` from the sieve bound
`SieveBound K` and an *eventual* bound `normalizedGapMean N ≤ M`. This file weakens the second
input to a *frequent* one: for every `ε > 0`, infinitely many `N` have
`normalizedGapMean N ≤ M + ε`.

For a fixed `ε`, take a strictly increasing sequence `φ` of good prefix lengths, all positive.
The empirical law indexed by `φ k - 1` has truncated first moment at most
`normalizedGapMean (φ k)`. Extract a weakly convergent subsequence. Lower semicontinuity of the
truncated first moment bounds the limit's truncated moment by `M + ε`. The accepted domination
and support lemmas then give `c + 1 / (4K) ≤ M + ε` for any lower bound `c` of the limit points.
Let `ε → 0` at `c = inf limitPointSet`.

With `M = 1`, the frequent hypothesis follows from Chebyshev's factorial identity, with no prime
number theorem. The sieve bound `SieveBound K` stays a hypothesis here.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

/-- The `N - 1` / `N` convention: for `N > 0` the empirical law indexed by `N - 1` samples the
first `N` gap indices, so its truncated first moment is at most `normalizedGapMean N`. -/
theorem lintegral_min_empiricalGapLaw_pred_le {N : ℕ} (hN : 0 < N) (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x R) ∂(empiricalGapLaw (N - 1) : Measure ℝ) ≤
      ENNReal.ofReal (normalizedGapMean N) := by
  have h := lintegral_min_empiricalGapLaw_le (N - 1) R
  rwa [Nat.sub_add_cancel hN] at h

variable {K : ℝ≥0}

/-- A frequent upper bound `M` for the prefix means bounds the truncated first moment of some
weak limit of empirical laws along a sequence of prefix lengths tending to infinity. -/
theorem exists_tendsto_lintegral_min_le_of_frequently {M : ℝ}
    (hM : ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      ∀ R : ℝ, ∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal M := by
  obtain ⟨φ, hφ, hgood⟩ := extraction_of_frequently_atTop
    (hM.and_eventually (eventually_ge_atTop 1))
  obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq fun k => φ k - 1
  have htend : Tendsto (fun k => φ (ψ k) - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
  refine ⟨μ, fun k => φ (ψ k) - 1, htend, hlim, fun R => ?_⟩
  have h := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) (clampAt R)
  have h' : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (min x R)
      ∂(empiricalGapLaw (φ (ψ k) - 1) : Measure ℝ)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ))) := h
  refine le_of_tendsto' h' fun k => ?_
  exact (lintegral_min_empiricalGapLaw_pred_le (hgood (ψ k)).2 R).trans
    (ENNReal.ofReal_le_ofReal (hgood (ψ k)).1)

/-- **Conditional small gaps, frequent form.** Under the sieve bound, if every limit point is at
least `c` and infinitely many prefix means are at most `M`, then `c + 1 / (4K) ≤ M`. -/
theorem add_inv_four_mul_le_of_frequently (hK : SieveBound K) {M c : ℝ}
    (hM : ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M)
    (hc : ∀ x ∈ _root_.Erdos5.limitPointSet, c ≤ x) :
    c + 1 / (4 * K) ≤ M := by
  have hK0 : (0 : ℝ) < K := by
    have := ne_zero_of_sieveBound hK
    positivity
  wlog hc0 : 0 ≤ c generalizing c
  · have h := this (c := 0) (fun x hx => _root_.Erdos5.limitPointSet_subset_Ici hx) le_rfl
    linarith [not_le.mp hc0]
  have hM0 : 0 ≤ M := by
    obtain ⟨N, hN⟩ := hM.exists
    exact (normalizedGapMean_nonneg N).trans hN
  obtain ⟨μ, φ, hφ, hlim, hmom⟩ := exists_tendsto_lintegral_min_le_of_frequently hM
  have hle := le_smul_volume_of_sieveBound hK hφ hlim
  have h0 : (μ : Measure ℝ) (Iio c) = 0 :=
    measure_mono_null (fun x hx hmem => (not_le.mpr hx) (hc x hmem))
      (measure_compl_limitPointSet_eq_zero hφ hlim)
  have hs : (0 : ℝ) ≤ 1 / (2 * K) := by positivity
  have h := (le_lintegral_min hle hc0 hs h0).trans (hmom _)
  rw [ENNReal.ofReal_le_ofReal_iff hM0] at h
  have heq : c + 1 / (2 * K) * (1 - K * (1 / (2 * K))) = c + 1 / (4 * K) := by
    field_simp
    ring
  linarith

/-- The infimum of the limit points is itself a limit point. -/
theorem sInf_limitPointSet_mem :
    sInf _root_.Erdos5.limitPointSet ∈ _root_.Erdos5.limitPointSet := by
  have hne : _root_.Erdos5.limitPointSet.Nonempty := by
    obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq id
    have h1 := measure_limitPointSet_eq_one hψ.tendsto_atTop hlim
    exact nonempty_of_measure_ne_zero (by rw [h1]; exact one_ne_zero)
  exact _root_.Erdos5.isClosed_limitPointSet.csInf_mem hne
    ⟨0, fun x hx => _root_.Erdos5.limitPointSet_subset_Ici hx⟩

/-- **Step 3 of the PNT-free route.** Under the sieve bound, if for every `ε > 0` infinitely many
prefix means are at most `M + ε`, some limit point is at most `M - 1 / (4K)`. -/
theorem exists_mem_limitPointSet_le_of_frequently (hK : SieveBound K) {M : ℝ}
    (hM : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ M + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ M - 1 / (4 * (K : ℝ)) := by
  have hbdd : BddBelow _root_.Erdos5.limitPointSet :=
    ⟨0, fun x hx => _root_.Erdos5.limitPointSet_subset_Ici hx⟩
  refine ⟨sInf _root_.Erdos5.limitPointSet, sInf_limitPointSet_mem, ?_⟩
  refine le_sub_iff_add_le.mpr (le_of_forall_pos_le_add fun δ hδ => ?_)
  exact add_inv_four_mul_le_of_frequently hK (hM δ hδ) fun x hx => csInf_le hbdd hx

/-- The case `M = 1`: under the sieve bound, if for every `ε > 0` infinitely many prefix means are
at most `1 + ε`, some limit point is at most `1 - 1 / (4K)`. -/
theorem exists_mem_limitPointSet_le_one_sub_of_frequently (hK : SieveBound K)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 1 - 1 / (4 * (K : ℝ)) :=
  exists_mem_limitPointSet_le_of_frequently hK h1

/-- Under the same hypotheses, some limit point is below `1`. -/
theorem exists_mem_limitPointSet_lt_one_of_frequently (hK : SieveBound K)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x < 1 := by
  obtain ⟨x, hx, hle⟩ := exists_mem_limitPointSet_le_one_sub_of_frequently hK h1
  have hK0 : (0 : ℝ) < K := by
    have := ne_zero_of_sieveBound hK
    positivity
  have h4 : 0 < 1 / (4 * (K : ℝ)) := by positivity
  exact ⟨x, hx, hle.trans_lt (by linarith)⟩

/-- The concrete case `K = 3`: a limit point at most `11 / 12`. -/
theorem exists_mem_limitPointSet_le_eleven_twelfths (hK : SieveBound 3)
    (h1 : ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + ε) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 11 / 12 := by
  obtain ⟨x, hx, hle⟩ := exists_mem_limitPointSet_le_one_sub_of_frequently hK h1
  refine ⟨x, hx, hle.trans_eq ?_⟩
  norm_num

end ErdosSwarm.Erdos5
