import ErdosSwarm.Erdos5SieveRicci

/-!
# Erdős #5: a small normalized gap from a sieve upper bound (conditional)

Erdős (1940) showed that `(p_{n+1} - p_n) / log p_n` has a limit point below `1`. His inputs were
the prime number theorem, which makes the mean normalized gap tend to `1`, and Brun's sieve upper
bound for prime pairs. This file proves the measure-theoretic half, with both inputs as
hypotheses.

Let `μ` be a weak limit of the empirical gap laws. Under `SieveBound K`, `μ ≤ K • volume`, and
`μ` is carried by `limitPointSet`. If every limit point is at least `c`, then `μ` lives on
`[c, ∞)`. It gives `(c, c + s]` mass at most `K s`, so the truncated first moment of `μ` is at
least `c + s (1 - K s)`. The truncated first moment is lower semicontinuous under weak
convergence, so it is at most any eventual bound `M` on the prefix means. Taking `s = 1 / (2K)`
gives `c + 1 / (4K) ≤ M`. Neither the sieve bound nor the prime number theorem is proved here.
-/

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

/-- The truncation `x ↦ max 0 (min x R)` as a bounded continuous `ℝ≥0`-valued function. -/
noncomputable def clampAt (R : ℝ) : ℝ →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (min x R).toNNReal,
      continuous_real_toNNReal.comp (continuous_id.min continuous_const)⟩ R.toNNReal (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      rw [NNReal.dist_eq, Real.coe_toNNReal', Real.coe_toNNReal', Real.coe_toNNReal', abs_le]
      constructor <;>
      · simp only [max_def, min_def]
        split_ifs <;> linarith)

theorem clampAt_apply (R x : ℝ) : (clampAt R x : ℝ≥0∞) = ENNReal.ofReal (min x R) := rfl

theorem normalizedGapMean_nonneg (N : ℕ) : 0 ≤ normalizedGapMean N :=
  div_nonneg (Finset.sum_nonneg fun n _ => _root_.Erdos5.normalizedGap_nonneg n) (Nat.cast_nonneg _)

/-- The truncated first moment of an empirical law is at most the prefix mean. -/
theorem lintegral_min_empiricalGapLaw_le (N : ℕ) (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x R) ∂(empiricalGapLaw N : Measure ℝ) ≤
      ENNReal.ofReal (normalizedGapMean (N + 1)) := by
  have hm : Measurable _root_.Erdos5.normalizedGap := measurable_of_countable _
  change ∫⁻ x, ENNReal.ofReal (min x R) ∂((PMF.uniformOfFinset (Finset.range (N + 1))
    (by simp)).map _root_.Erdos5.normalizedGap).toMeasure ≤ _
  rw [← PMF.toMeasure_map _ _ hm, lintegral_map (by fun_prop) hm, lintegral_countable']
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFinset_apply, Finset.card_range]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by simp [hn])]
  have hN : (0 : ℝ) < N + 1 := by positivity
  calc ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal (min (_root_.Erdos5.normalizedGap n) R) *
        (if n ∈ Finset.range (N + 1) then ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
      ≤ ∑ n ∈ Finset.range (N + 1), ENNReal.ofReal (_root_.Erdos5.normalizedGap n / (N + 1)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [if_pos hn, ENNReal.ofReal_div_of_pos hN, div_eq_mul_inv]
        gcongr
        · exact min_le_left _ _
        · exact le_of_eq (by norm_cast)
    _ = ENNReal.ofReal (normalizedGapMean (N + 1)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun n _ =>
          div_nonneg (_root_.Erdos5.normalizedGap_nonneg n) hN.le, ← Finset.sum_div]
        simp [normalizedGapMean]

variable {K : ℝ≥0} {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ}

/-- An eventual upper bound `M` for the prefix means bounds the truncated first moment of every
weak limit along `φ → ∞`. -/
theorem lintegral_min_le_of_tendsto (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) {M : ℝ}
    (hM : ∀ᶠ N in atTop, normalizedGapMean N ≤ M) (R : ℝ) :
    ∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal M := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ) (clampAt R)
  have h' : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (min x R) ∂(empiricalGapLaw (φ k) : Measure ℝ))
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ))) := h
  refine le_of_tendsto h' ?_
  filter_upwards [hφ.eventually ((tendsto_add_atTop_nat 1).eventually hM)] with k hk
  exact (lintegral_min_empiricalGapLaw_le _ R).trans (ENNReal.ofReal_le_ofReal hk)

/-- A probability law on `[c, ∞)` with density at most `K` has truncated first moment at least
`c + s (1 - K s)`. -/
theorem le_lintegral_min {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν ≤ K • (volume : Measure ℝ)) {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h0 : ν (Iio c) = 0) :
    ENNReal.ofReal (c + s * (1 - K * s)) ≤ ∫⁻ x, ENNReal.ofReal (min x (c + s)) ∂ν := by
  have hpt : ∀ x, (Ici c).indicator (fun _ => ENNReal.ofReal c) x +
      (Ioi (c + s)).indicator (fun _ => ENNReal.ofReal s) x ≤ ENNReal.ofReal (min x (c + s)) := by
    intro x
    by_cases hx : c ≤ x
    · by_cases hx' : c + s < x
      · rw [indicator_of_mem (show x ∈ Ici c from hx), indicator_of_mem (show x ∈ Ioi (c + s) from hx'),
          ← ENNReal.ofReal_add hc hs, min_eq_right hx'.le]
      · rw [indicator_of_mem (show x ∈ Ici c from hx),
          indicator_of_notMem (show x ∉ Ioi (c + s) from hx'), add_zero]
        exact ENNReal.ofReal_le_ofReal (le_min hx (by linarith))
    · rw [indicator_of_notMem (show x ∉ Ici c from hx),
        indicator_of_notMem (show x ∉ Ioi (c + s) from fun h => hx (by simp only [mem_Ioi] at h; linarith)),
        add_zero]
      exact bot_le
  have hIcc : ν.real (Icc c (c + s)) ≤ K * s := by
    have h1 : ν (Icc c (c + s)) ≤ ENNReal.ofReal (K * s) := by
      calc ν (Icc c (c + s)) ≤ (K • (volume : Measure ℝ)) (Icc c (c + s)) := hν _
        _ = ENNReal.ofReal (K * s) := by
          rw [Measure.coe_nnreal_smul_apply, Real.volume_Icc, add_sub_cancel_left,
            ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hIic : ν.real (Iic (c + s)) ≤ K * s := by
    calc ν.real (Iic (c + s)) ≤ ν.real (Iio c ∪ Icc c (c + s)) :=
          measureReal_mono (fun x hx => by
            by_cases h : x < c
            · exact Or.inl h
            · exact Or.inr ⟨not_lt.mp h, hx⟩)
      _ ≤ ν.real (Iio c) + ν.real (Icc c (c + s)) := measureReal_union_le _ _
      _ ≤ K * s := by rw [measureReal_def, h0]; simpa using hIcc
  have hIoi : 1 - K * s ≤ ν.real (Ioi (c + s)) := by
    rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
    linarith
  have hIci : ν (Ici c) = 1 := by
    rw [← compl_Iio, prob_compl_eq_one_sub measurableSet_Iio, h0, tsub_zero]
  calc ENNReal.ofReal (c + s * (1 - K * s)) ≤ ENNReal.ofReal (c + s * ν.real (Ioi (c + s))) :=
        ENNReal.ofReal_le_ofReal (by gcongr)
    _ = ENNReal.ofReal c * ν (Ici c) + ENNReal.ofReal s * ν (Ioi (c + s)) := by
        rw [hIci, mul_one, ENNReal.ofReal_add hc (mul_nonneg hs measureReal_nonneg),
          ENNReal.ofReal_mul hs, ofReal_measureReal]
    _ = ∫⁻ x, ((Ici c).indicator (fun _ => ENNReal.ofReal c) x +
          (Ioi (c + s)).indicator (fun _ => ENNReal.ofReal s) x) ∂ν := by
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Ici),
          lintegral_indicator_const measurableSet_Ici, lintegral_indicator_const measurableSet_Ioi]
    _ ≤ ∫⁻ x, ENNReal.ofReal (min x (c + s)) ∂ν := lintegral_mono hpt

/-- Under the sieve bound, `K ≠ 0`. -/
theorem ne_zero_of_sieveBound (hK : SieveBound K) : K ≠ 0 := by
  rintro rfl
  have h1 := one_le_mul_volume_limitPointSet_of_sieveBound hK
  simp at h1

/-- **Conditional small gaps.** Under the sieve bound, if every limit point is at least `c` and
the prefix means are eventually at most `M`, then `c + 1 / (4K) ≤ M`. -/
theorem add_inv_four_mul_le_of_sieveBound (hK : SieveBound K) {M c : ℝ}
    (hM : ∀ᶠ N in atTop, normalizedGapMean N ≤ M)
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
  obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq id
  have hψ' : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hlim' : Tendsto (fun k => empiricalGapLaw (ψ k)) atTop (𝓝 μ) := hlim
  have hle := le_smul_volume_of_sieveBound hK hψ' hlim'
  have h0 : (μ : Measure ℝ) (Iio c) = 0 :=
    measure_mono_null (fun x hx hmem => (not_le.mpr hx) (hc x hmem))
      (measure_compl_limitPointSet_eq_zero hψ' hlim')
  have hs : (0 : ℝ) ≤ 1 / (2 * K) := by positivity
  have h := (le_lintegral_min hle hc0 hs h0).trans (lintegral_min_le_of_tendsto hψ' hlim' hM _)
  rw [ENNReal.ofReal_le_ofReal_iff hM0] at h
  have heq : c + 1 / (2 * K) * (1 - K * (1 / (2 * K))) = c + 1 / (4 * K) := by
    field_simp
    ring
  linarith

/-- Under the sieve bound, some limit point is at most `M - 1 / (4K)` whenever the prefix means
are eventually at most `M`. -/
theorem exists_mem_limitPointSet_le_of_sieveBound (hK : SieveBound K) {M : ℝ}
    (hM : ∀ᶠ N in atTop, normalizedGapMean N ≤ M) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ M - 1 / (4 * K) := by
  have hne : _root_.Erdos5.limitPointSet.Nonempty := by
    obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq id
    have h1 := measure_limitPointSet_eq_one hψ.tendsto_atTop hlim
    exact nonempty_of_measure_ne_zero (by rw [h1]; exact one_ne_zero)
  have hbdd : BddBelow _root_.Erdos5.limitPointSet :=
    ⟨0, fun x hx => _root_.Erdos5.limitPointSet_subset_Ici hx⟩
  refine ⟨sInf _root_.Erdos5.limitPointSet,
    _root_.Erdos5.isClosed_limitPointSet.csInf_mem hne hbdd, ?_⟩
  have := add_inv_four_mul_le_of_sieveBound hK hM fun x hx => csInf_le hbdd hx
  linarith

/-- **Conditional Erdős 1940.** If moreover `p_N ∼ N log N` (the prime number theorem), some limit
point is at most `1 - 1 / (4K)`. -/
theorem exists_mem_limitPointSet_le_one_sub_of_sieveBound (hK : SieveBound K)
    (hpnt : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 1)) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x ≤ 1 - 1 / (4 * K) := by
  have hmean := (tendsto_normalizedGapMean_iff 1).mpr hpnt
  have hne : _root_.Erdos5.limitPointSet.Nonempty := by
    obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq id
    have h1 := measure_limitPointSet_eq_one hψ.tendsto_atTop hlim
    exact nonempty_of_measure_ne_zero (by rw [h1]; exact one_ne_zero)
  have hbdd : BddBelow _root_.Erdos5.limitPointSet :=
    ⟨0, fun x hx => _root_.Erdos5.limitPointSet_subset_Ici hx⟩
  refine ⟨sInf _root_.Erdos5.limitPointSet,
    _root_.Erdos5.isClosed_limitPointSet.csInf_mem hne hbdd, ?_⟩
  refine le_sub_iff_add_le.mpr (le_of_forall_pos_le_add fun δ hδ => ?_)
  exact add_inv_four_mul_le_of_sieveBound hK
    (hmean.eventually (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + δ)))
    fun x hx => csInf_le hbdd hx

/-- Under the sieve bound and the prime number theorem, some limit point is below `1`. -/
theorem exists_mem_limitPointSet_lt_one_of_sieveBound (hK : SieveBound K)
    (hpnt : Tendsto (fun N : ℕ => (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N)) atTop (𝓝 1)) :
    ∃ x ∈ _root_.Erdos5.limitPointSet, x < 1 := by
  obtain ⟨x, hx, hle⟩ := exists_mem_limitPointSet_le_one_sub_of_sieveBound hK hpnt
  have hK0 : (0 : ℝ) < K := by
    have := ne_zero_of_sieveBound hK
    positivity
  have h4 : 0 < 1 / (4 * (K : ℝ)) := by positivity
  exact ⟨x, hx, hle.trans_lt (by linarith)⟩

end ErdosSwarm.Erdos5
