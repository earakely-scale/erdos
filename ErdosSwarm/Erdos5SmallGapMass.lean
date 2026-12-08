import ErdosSwarm.Erdos5FrequentSmallGap
import ErdosSwarm.Erdos5PrefixMeanFrequency
import ErdosSwarm.Erdos5SieveBoundUnconditional
import ErdosSwarm.Erdos5TruncatedMoment

/-!
# Lebesgue measure and frequency of normalized prime gaps in `(0, 1)`

For any sieve constant `K`, the limit points in `(0, 1)` have Lebesgue measure at least
`1 / (2 K (K + 1))`. For every threshold below `1 / (2 (K + 1))`, the proportion of gaps
in this open interval exceeds the threshold along arbitrarily long prefixes.

Take a weak limit of empirical laws along prefixes of mean at most `1 + ε`. Truncate the
first moment at `R = 1 + 1/K`. The density bound controls the integral of `R - x` over
`[1, R]` by `1/(2K)`. The rest of the shortfall forces mass below `1`. The weak limit
gives zero mass to nonpositive points and is carried by the set of limit points.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

variable {K : ℝ≥0}

private theorem sieveConstant_pos (hK : SieveBound K) : 0 < (K : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ne_zero_of_sieveBound hK))

private theorem measure_Ioo_zero_one_eq_Iio {μ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hlim : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (hdom : (μ : Measure ℝ) ≤ K • (volume : Measure ℝ)) :
    (μ : Measure ℝ) (Ioo 0 1) = (μ : Measure ℝ) (Iio 1) := by
  have hzero : (μ : Measure ℝ) {(0 : ℝ)} = 0 := by
    apply le_antisymm ((hdom _).trans ?_) bot_le
    simp
  have hsub : Iio (0 : ℝ) ⊆ _root_.Erdos5.limitPointSetᶜ := by
    intro x hx hmem
    exact (show x < 0 from hx).not_ge (_root_.Erdos5.limitPointSet_subset_Ici hmem)
  have hneg : (μ : Measure ℝ) (Iio 0) = 0 :=
    measure_mono_null hsub (measure_compl_limitPointSet_eq_zero hφ hlim)
  rw [← Ioi_inter_Iio, inter_comm]
  apply measure_inter_conull
  rw [compl_Ioi, ← measure_congr (Iio_ae_eq_Iic' hzero)]
  exact hneg

/-- Each threshold strictly below the claimed proportion is exceeded by some weak limit. -/
private theorem exists_lt_limit_mass_Ioo_zero_one (hK : SieveBound K) {θ : ℝ}
    (hθ : θ < 1 / (2 * ((K : ℝ) + 1))) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      θ < (μ : Measure ℝ).real (Ioo 0 1) := by
  have hKpos := sieveConstant_pos hK
  let s : ℝ := 1 / K
  have hs : 0 < s := one_div_pos.mpr hKpos
  have hR : 0 < 1 + s := by linarith
  have hscale : (1 + s) * (1 / (2 * ((K : ℝ) + 1))) = s / 2 := by
    dsimp [s]
    field_simp
  have hθ' : (1 + s) * θ < s / 2 := (mul_lt_mul_of_pos_left hθ hR).trans_eq hscale
  obtain ⟨ε, hε, hεθ⟩ := exists_between (sub_pos.mpr hθ')
  obtain ⟨μ, φ, hφ, hlim, hmom⟩ :=
    exists_tendsto_lintegral_min_le_of_frequently (frequently_normalizedGapMean_le hε)
  refine ⟨μ, φ, hφ, hlim, ?_⟩
  have hdom := le_smul_volume_of_sieveBound hK hφ hlim
  have hshort := le_lintegral_min_add_shortfall hdom zero_le_one hs.le
  have hmoment : 1 + s ≤ (1 + ε) + (K : ℝ) * s ^ 2 / 2 +
      (1 + s) * (μ : Measure ℝ).real (Ioo 0 1) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    conv_rhs =>
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hR.le,
        ofReal_measureReal, measure_Ioo_zero_one_eq_Iio hφ hlim hdom]
    exact hshort.trans (add_le_add (add_le_add (hmom _) le_rfl) le_rfl)
  have htriangle : (K : ℝ) * s ^ 2 / 2 = s / 2 := by
    dsimp [s]
    field_simp
  rw [htriangle] at hmoment
  by_contra! hsmall
  linarith [mul_le_mul_of_nonneg_left hsmall hR.le]

/-- Given a sieve constant `K`, the limit points strictly between zero and one have Lebesgue
measure at least `1 / (2 K (K + 1))`. -/
theorem le_volume_limitPointSet_inter_Ioo_zero_one (hK : SieveBound K) :
    ENNReal.ofReal (1 / (2 * (K : ℝ) * (K + 1))) ≤
      volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 1) := by
  let S := _root_.Erdos5.limitPointSet ∩ Ioo 0 1
  have hfin : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (show S ⊆ Ioo 0 1 from inter_subset_right))
  have hmass : 1 / (2 * ((K : ℝ) + 1)) ≤ K * volume.real S := by
    apply le_of_forall_lt
    intro θ hθ
    obtain ⟨μ, φ, hφ, hlim, hμ⟩ := exists_lt_limit_mass_Ioo_zero_one hK hθ
    have hS : (μ : Measure ℝ) S = (μ : Measure ℝ) (Ioo 0 1) := by
      rw [show S = Ioo 0 1 ∩ _root_.Erdos5.limitPointSet from inter_comm _ _]
      exact measure_inter_conull (measure_compl_limitPointSet_eq_zero hφ hlim)
    have hbound := le_smul_volume_of_sieveBound hK hφ hlim S
    rw [hS, Measure.coe_nnreal_smul_apply] at hbound
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) hbound
    exact hμ.trans_le (by simpa [measureReal_def] using ht)
  change ENNReal.ofReal _ ≤ volume S
  rw [← ofReal_measureReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rw [show (1 : ℝ) / (2 * K * (K + 1)) = (1 / (2 * ((K : ℝ) + 1))) / K by
    rw [div_div, mul_right_comm]]
  exact (div_le_iff₀ (sieveConstant_pos hK)).mpr (hmass.trans_eq (mul_comm _ _))

/-- For every threshold below `1 / (2 (K + 1))`, arbitrarily long empirical prefixes have
a larger proportion of normalized gaps strictly between zero and one. -/
theorem frequently_lt_empiricalGapLaw_Ioo_zero_one (hK : SieveBound K) {θ : ℝ}
    (hθ : θ < 1 / (2 * ((K : ℝ) + 1))) :
    ∃ᶠ N : ℕ in atTop, θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) := by
  obtain ⟨μ, φ, hφ, hlim, hμ⟩ := exists_lt_limit_mass_Ioo_zero_one hK hθ
  have hfront : (μ : Measure ℝ) (frontier (Ioo 0 1)) = 0 := by
    apply le_antisymm ((le_smul_volume_of_sieveBound hK hφ hlim _).trans ?_) bot_le
    have hpair := ((finite_singleton (1 : ℝ)).insert 0).measure_zero volume
    simp [frontier_Ioo zero_lt_one, hpair]
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmass
  exact hφ.frequently (hreal.eventually (Ioi_mem_nhds hμ)).frequently

/-- Unconditionally, the limit points in `(0, 1)` have positive Lebesgue measure. -/
theorem volume_limitPointSet_inter_Ioo_zero_one_pos :
    0 < volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 1) := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  have hpos := sieveConstant_pos hK
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
    (le_volume_limitPointSet_inter_Ioo_zero_one hK)

/-- Some positive proportion of normalized gaps lies in `(0, 1)` along arbitrarily long
prefixes, unconditionally. -/
theorem exists_pos_frequently_lt_empiricalGapLaw_Ioo_zero_one :
    ∃ θ > (0 : ℝ), ∃ᶠ N : ℕ in atTop, θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) := by
  obtain ⟨K, hK⟩ := exists_sieveBound
  have hpos : 0 < 1 / (2 * ((K : ℝ) + 1)) := by positivity
  exact ⟨_, half_pos hpos, frequently_lt_empiricalGapLaw_Ioo_zero_one hK (half_lt_self hpos)⟩

end ErdosSwarm.Erdos5
