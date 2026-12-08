import ErdosSwarm.Erdos5SharpSmallGapMass
import ErdosSwarm.Erdos5SieveBoundUnconditional
import ErdosSwarm.Erdos5MeanLimitLaw

/-!
# A lower bound for the mass of normalized prime gaps below every cutoff

For a sieve constant `K` and a cutoff `c`, put `A = 1 + K c`, `D = 1 + 2 K (c - 1)` and
`b_K(c) = D / (A + √(A² - 2D))`. Take one weak limit `μ` of the empirical gap laws whose first
moment is at most `1`. It has density at most `K` and no mass below `0`. With `p = μ (Iio c)`,
the split first-moment bound gives `c (1 - p) + (p² + (1 - p)²) / (2K) ≤ 1`, that is
`2p² - 2Ap + D ≤ 0`. The discriminant is `A² - 2D = (Kc - 1)² + 4K - 2`, which is nonnegative
because every sieve constant is at least `1 / 2`. So `p` is at least the smaller root
`(A - √(A² - 2D)) / 2 = b_K(c)`.

All cutoffs use the same subsequence of prefixes. The bound is positive exactly when
`1 - 1 / (2K) < c`. At `c = 1` it is the constant `1 / (K + 1 + √((K + 1)² - 2))` of
`Erdos5SharpSmallGapMass`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

/-- The lower bound `b_K(c) = D / (A + √(A² - 2D))`, where `A = 1 + K c` and
`D = 1 + 2 K (c - 1)`. -/
noncomputable def gapMassProfile (K c : ℝ) : ℝ :=
  (1 + 2 * K * (c - 1)) /
    ((1 + K * c) + Real.sqrt ((1 + K * c) ^ 2 - 2 * (1 + 2 * K * (c - 1))))

/-- At `c = 1` the bound is `1 / (K + 1 + √((K + 1)² - 2))`, the constant of
`Erdos5SharpSmallGapMass`. -/
theorem gapMassProfile_one (K : ℝ) :
    gapMassProfile K 1 = 1 / (K + 1 + Real.sqrt ((K + 1) ^ 2 - 2)) := by
  rw [gapMassProfile]
  congr 1 <;> ring_nf

/-- If `2p² - 2Ap + D ≤ 0` and `s = √(A² - 2D)`, then `p` is at least the smaller root
`D / (A + s) = (A - s) / 2`. -/
private theorem div_le_of_quad_nonpos {A D s p : ℝ} (hs : 0 ≤ s) (hs2 : s ^ 2 = A ^ 2 - 2 * D)
    (hA : 0 < A + s) (hq : 2 * p ^ 2 - 2 * A * p + D ≤ 0) : D / (A + s) ≤ p := by
  have hb : D / (A + s) = (A - s) / 2 := by
    rw [div_eq_div_iff hA.ne' two_ne_zero]
    nlinarith
  rw [hb]
  by_contra! h
  have h1 : p - (A - s) / 2 < 0 := by linarith
  have h2 : p - (A + s) / 2 < 0 := by linarith
  have heq : 2 * p ^ 2 - 2 * A * p + D = 2 * ((p - (A - s) / 2) * (p - (A + s) / 2)) := by
    linear_combination (1 / 2 : ℝ) * hs2
  nlinarith [mul_pos_of_neg_of_neg h1 h2]

/-- The denominator of `b_K(c)` is positive for `K, c ≥ 0`. -/
private theorem gapMassProfile_den_pos {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) :
    0 < (1 + K * c) + Real.sqrt ((1 + K * c) ^ 2 - 2 * (1 + 2 * K * (c - 1))) := by
  have := mul_nonneg hK hc
  have := Real.sqrt_nonneg ((1 + K * c) ^ 2 - 2 * (1 + 2 * K * (c - 1)))
  linarith

/-- `b_K(c)` is positive exactly when `1 - 1 / (2K) < c`, for `K > 0` and `c ≥ 0`. -/
theorem gapMassProfile_pos_iff {K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) :
    0 < gapMassProfile K c ↔ 1 - 1 / (2 * K) < c := by
  rw [gapMassProfile, div_pos_iff_of_pos_right (gapMassProfile_den_pos hK.le hc),
    sub_lt_comm, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- A probability law on `[0, ∞)` with density at most `K ≥ 1/2` and first moment at most `1`
puts mass at least `b_K(c)` below every cutoff `c ≥ 0`. -/
theorem gapMassProfile_le_measureReal_Iio {ν : Measure ℝ} [IsProbabilityMeasure ν] {K : ℝ≥0}
    {c : ℝ} (hν : ν ≤ K • (volume : Measure ℝ)) (hK : 1 / 2 ≤ (K : ℝ)) (h0 : ν (Iio 0) = 0)
    (h1 : ∫⁻ x, ENNReal.ofReal x ∂ν ≤ ENNReal.ofReal 1) (hc : 0 ≤ c) :
    gapMassProfile K c ≤ ν.real (Iio c) := by
  have hKpos : 0 < (K : ℝ) := by linarith
  have hsplit := split_mass_le_lintegral_min hν hKpos h0 hc
  dsimp only at hsplit
  have hmono : ∫⁻ x, ENNReal.ofReal (min x (c + 1 / (K : ℝ))) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal x ∂ν :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (min_le_left _ _)
  have hle := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ((hsplit.trans hmono).trans h1)
  set p := ν.real (Iio c)
  have hfrac : (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ)) ≤ 1 - c * (1 - p) := by linarith
  rw [div_le_iff₀ (by positivity)] at hfrac
  have hq : 2 * p ^ 2 - 2 * (1 + K * c) * p + (1 + 2 * K * (c - 1)) ≤ 0 := by nlinarith
  have hdisc : 0 ≤ (1 + (K : ℝ) * c) ^ 2 - 2 * (1 + 2 * K * (c - 1)) := by
    nlinarith [sq_nonneg ((K : ℝ) * c - 1)]
  exact div_le_of_quad_nonpos (Real.sqrt_nonneg _) (Real.sq_sqrt hdisc)
    (gapMassProfile_den_pos hKpos.le hc) hq

private theorem measure_Iio_zero_of_tendsto' {μ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hlim : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ _root_.Erdos5.limitPointSetᶜ := by
    intro x hx hmem
    exact (show x < 0 from hx).not_ge (_root_.Erdos5.limitPointSet_subset_Ici hmem)
  exact measure_mono_null hsub (measure_compl_limitPointSet_eq_zero hφ hlim)

private theorem measure_Ioo_zero_eq_Iio {μ : Measure ℝ} {K : ℝ≥0} (c : ℝ)
    (hdom : μ ≤ K • (volume : Measure ℝ)) (h0 : μ (Iio 0) = 0) :
    μ (Ioo 0 c) = μ (Iio c) := by
  have hzero : μ {(0 : ℝ)} = 0 := by
    apply le_antisymm ((hdom _).trans ?_) bot_le
    simp
  rw [← Ioi_inter_Iio, inter_comm]
  apply measure_inter_conull
  rw [compl_Ioi, ← measure_congr (Iio_ae_eq_Iic' hzero)]
  exact h0

variable {K : ℝ≥0}

/-- Along a weak limit of empirical laws with first moment at most `1`, for every cutoff
`c ≥ 0`, the empirical proportions of normalized gaps in `(0, c)` converge to the mass of the
limit there, and that mass is at least `b_K(c)`. -/
theorem tendsto_gapMassProfile_le_of_tendsto (hK : SieveBound K) {μ : ProbabilityMeasure ℝ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (h1 : ∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ) ≤ ENNReal.ofReal 1) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun k => (empiricalGapLaw (φ k) : Measure ℝ).real (Ioo 0 c)) atTop
        (𝓝 ((μ : Measure ℝ).real (Ioo 0 c))) ∧
      gapMassProfile K c ≤ (μ : Measure ℝ).real (Ioo 0 c) := by
  have hφ' := hφ.tendsto_atTop
  have hdom := le_smul_volume_of_sieveBound hK hφ' hlim
  have h0 := measure_Iio_zero_of_tendsto' hφ' hlim
  constructor
  · have hfront : (μ : Measure ℝ) (frontier (Ioo 0 c)) = 0 := by
      apply le_antisymm ((hdom _).trans ?_) bot_le
      rcases hc.eq_or_lt with rfl | hc'
      · simp
      · have hpair := ((finite_singleton c).insert 0).measure_zero volume
        simp [frontier_Ioo hc', hpair]
    have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmass
  · rw [measureReal_def, measure_Ioo_zero_eq_Iio c hdom h0, ← measureReal_def]
    exact gapMassProfile_le_measureReal_Iio hdom (half_le_of_sieveBound hK) h0 h1 hc

/-- The volume bound from one weak limit with first moment at most `1`. -/
theorem le_volume_limitPointSet_inter_Ioo_of_tendsto (hK : SieveBound K)
    {μ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (h1 : ∫⁻ x, ENNReal.ofReal x ∂(μ : Measure ℝ) ≤ ENNReal.ofReal 1) {c : ℝ} (hc : 0 ≤ c) :
    ENNReal.ofReal (gapMassProfile K c / K) ≤
      volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 c) := by
  have hKpos : 0 < (K : ℝ) := by linarith [half_le_of_sieveBound hK]
  let S := _root_.Erdos5.limitPointSet ∩ Ioo 0 c
  have hfin : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (show S ⊆ Ioo 0 c from inter_subset_right))
  have hμ := (tendsto_gapMassProfile_le_of_tendsto hK hφ hlim h1 hc).2
  have hS : (μ : Measure ℝ) S = (μ : Measure ℝ) (Ioo 0 c) := by
    rw [show S = Ioo 0 c ∩ _root_.Erdos5.limitPointSet from inter_comm _ _]
    exact measure_inter_conull (measure_compl_limitPointSet_eq_zero hφ.tendsto_atTop hlim)
  have hbound := le_smul_volume_of_sieveBound hK hφ.tendsto_atTop hlim S
  rw [hS, Measure.coe_nnreal_smul_apply] at hbound
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hbound
  have hmass : gapMassProfile K c ≤ K * volume.real S :=
    hμ.trans (by simpa [measureReal_def] using ht)
  change ENNReal.ofReal _ ≤ volume S
  rw [← ofReal_measureReal hfin]
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ hKpos).mpr (hmass.trans_eq (mul_comm _ _))

/-- One subsequence of prefixes serves every cutoff above `1 - 1 / (2K)`: the proportions of
normalized gaps in `(0, c)` converge, and the limit is at least `b_K(c) > 0`. -/
theorem exists_tendsto_gapMassProfile (hK : SieveBound K) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      ∀ c : ℝ, 0 ≤ c → 1 - 1 / (2 * (K : ℝ)) < c →
        Tendsto (fun k => (empiricalGapLaw (φ k) : Measure ℝ).real (Ioo 0 c)) atTop
          (𝓝 ((μ : Measure ℝ).real (Ioo 0 c))) ∧
        0 < gapMassProfile K c ∧ gapMassProfile K c ≤ (μ : Measure ℝ).real (Ioo 0 c) := by
  obtain ⟨μ, φ, hφ, hlim, h1⟩ := exists_tendsto_lintegral_le_one
  rw [← ENNReal.ofReal_one] at h1
  refine ⟨μ, φ, hφ, hlim, fun c hc hcK => ?_⟩
  have hKpos : 0 < (K : ℝ) := by linarith [half_le_of_sieveBound hK]
  obtain ⟨ht, hb⟩ := tendsto_gapMassProfile_le_of_tendsto hK hφ hlim h1 hc
  exact ⟨ht, (gapMassProfile_pos_iff hKpos hc).mpr hcK, hb⟩

/-- Given a sieve constant `K`, for every cutoff `c ≥ 0` the limit points in `(0, c)` have
Lebesgue measure at least `b_K(c) / K`. -/
theorem le_volume_limitPointSet_inter_Ioo_gapMassProfile (hK : SieveBound K) {c : ℝ}
    (hc : 0 ≤ c) :
    ENNReal.ofReal (gapMassProfile K c / K) ≤
      volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 c) := by
  obtain ⟨μ, φ, hφ, hlim, h1⟩ := exists_tendsto_lintegral_le_one
  rw [← ENNReal.ofReal_one] at h1
  exact le_volume_limitPointSet_inter_Ioo_of_tendsto hK hφ hlim h1 hc

/-- Given a sieve constant `K`, the limit points in `(0, c)` have positive Lebesgue measure for
every cutoff `c > 1 - 1 / (2K)`. -/
theorem volume_limitPointSet_inter_Ioo_pos (hK : SieveBound K) {c : ℝ}
    (hc : 1 - 1 / (2 * (K : ℝ)) < c) :
    0 < volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 c) := by
  have hhalf := half_le_of_sieveBound hK
  have hKpos : 0 < (K : ℝ) := by linarith
  have hc0 : 0 ≤ c := by
    have : 1 / (2 * (K : ℝ)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hb := (gapMassProfile_pos_iff hKpos hc0).mpr hc
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos hb hKpos))
    (le_volume_limitPointSet_inter_Ioo_gapMassProfile hK hc0)

/-- Unconditionally, for some sieve constant `K`, the limit points in `(0, c)` have positive
Lebesgue measure for every cutoff `c > 1 - 1 / (2K)`. -/
theorem exists_sieveBound_volume_limitPointSet_inter_Ioo_pos :
    ∃ K : ℝ≥0, SieveBound K ∧ ∀ c : ℝ, 1 - 1 / (2 * (K : ℝ)) < c →
      0 < volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 c) := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  exact ⟨K, hK, fun c hc => volume_limitPointSet_inter_Ioo_pos hK hc⟩

end ErdosSwarm.Erdos5
