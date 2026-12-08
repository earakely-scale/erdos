import ErdosSwarm.Erdos5SmallGapMass
import ErdosSwarm.Erdos5SplitMoment

/-!
# Sharp frequency of normalized prime gaps in `(0, 1)`

For a sieve constant `K` put `b = 1 / (K + 1 + √((K + 1)² - 2))`. The limit points in `(0, 1)`
have Lebesgue measure at least `b / K`. For every threshold below `b`, the proportion of gaps
in this open interval exceeds the threshold along arbitrarily long prefixes. This improves the
constant `1 / (2 (K + 1))` of `Erdos5SmallGapMass`.

Take a weak limit `μ` of empirical laws along prefixes of mean at most `1 + ε`. It has density
at most `K` and no mass below `0`. With `p = μ (Iio 1)`, the split first-moment bound at `c = 1`
gives `(1 - p) + (p² + (1 - p)²) / (2K) ≤ 1 + ε`, that is `2p² - 2(K + 1)p + 1 ≤ 2Kε`. The
smaller root of `2p² - 2(K + 1)p + 1` is `b`, so `p` exceeds any `θ < b` once `ε` is small.
The case `c = 0` of the same estimate shows that every sieve constant is at least `1 / 2`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

variable {K : ℝ≥0}

private theorem sharp_sieveConstant_pos (hK : SieveBound K) : 0 < (K : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (ne_zero_of_sieveBound hK))

private theorem measure_Iio_zero_of_tendsto {μ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hlim : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Iio 0) = 0 := by
  have hsub : Iio (0 : ℝ) ⊆ _root_.Erdos5.limitPointSetᶜ := by
    intro x hx hmem
    exact (show x < 0 from hx).not_ge (_root_.Erdos5.limitPointSet_subset_Ici hmem)
  exact measure_mono_null hsub (measure_compl_limitPointSet_eq_zero hφ hlim)

private theorem measure_Ioo_zero_one_eq_Iio_one {μ : ProbabilityMeasure ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) (hlim : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (hdom : (μ : Measure ℝ) ≤ K • (volume : Measure ℝ)) :
    (μ : Measure ℝ) (Ioo 0 1) = (μ : Measure ℝ) (Iio 1) := by
  have hzero : (μ : Measure ℝ) {(0 : ℝ)} = 0 := by
    apply le_antisymm ((hdom _).trans ?_) bot_le
    simp
  rw [← Ioi_inter_Iio, inter_comm]
  apply measure_inter_conull
  rw [compl_Ioi, ← measure_congr (Iio_ae_eq_Iic' hzero)]
  exact measure_Iio_zero_of_tendsto hφ hlim

/-- A probability law with no mass below `0`, density at most `K` and truncated first moment at
most `M` at the cutoff `1 + 1/K` satisfies `p² + (1 - p)² ≤ 2K (p + M - 1)`, where `p` is its
mass below `1`. For `M = 1` this is `p² + (1 - p)² ≤ 2Kp`. -/
theorem sq_add_sq_le_of_lintegral_min_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {M : ℝ}
    (hν : ν ≤ K • (volume : Measure ℝ)) (hK : 0 < (K : ℝ)) (h0 : ν (Iio 0) = 0)
    (hM : ∫⁻ x, ENNReal.ofReal (min x (1 + 1 / (K : ℝ))) ∂ν ≤ ENNReal.ofReal M) :
    ν.real (Iio 1) ^ 2 + (1 - ν.real (Iio 1)) ^ 2 ≤ 2 * K * (ν.real (Iio 1) + (M - 1)) := by
  have hsplit : ENNReal.ofReal (1 * (1 - ν.real (Iio 1)) +
      (ν.real (Iio 1) ^ 2 + (1 - ν.real (Iio 1)) ^ 2) / (2 * (K : ℝ))) ≤
      ∫⁻ x, ENNReal.ofReal (min x (1 + 1 / (K : ℝ))) ∂ν :=
    split_mass_le_lintegral_min hν hK h0 zero_le_one
  have h := hsplit.trans hM
  set p := ν.real (Iio 1)
  have hp1 : p ≤ 1 := measureReal_le_one
  have hq : 0 < (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ)) := by
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (2 * p - 1)]
  have hpos : 0 < 1 * (1 - p) + (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ)) := by nlinarith
  have hle := ((ENNReal.ofReal_le_ofReal_iff' (q := M)).mp h).resolve_right hpos.not_ge
  have hdiv : (p ^ 2 + (1 - p) ^ 2) / (2 * (K : ℝ)) ≤ p + (M - 1) := by linarith
  rw [div_le_iff₀ (by positivity)] at hdiv
  linarith

/-- A weak limit along prefixes of mean at most `1 + ε`, with density at most `K` and no mass
below zero. -/
private theorem exists_limit_of_pos (hK : SieveBound K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      (μ : Measure ℝ) ≤ K • (volume : Measure ℝ) ∧ (μ : Measure ℝ) (Iio 0) = 0 ∧
      ∀ R : ℝ, ∫⁻ x, ENNReal.ofReal (min x R) ∂(μ : Measure ℝ) ≤ ENNReal.ofReal (1 + ε) := by
  obtain ⟨μ, φ, hφ, hlim, hmom⟩ :=
    exists_tendsto_lintegral_min_le_of_frequently (frequently_normalizedGapMean_le hε)
  exact ⟨μ, φ, hφ, hlim, le_smul_volume_of_sieveBound hK hφ hlim,
    measure_Iio_zero_of_tendsto hφ hlim, hmom⟩

/-- Every sieve constant is at least `1 / 2`. -/
theorem half_le_of_sieveBound (hK : SieveBound K) : 1 / 2 ≤ (K : ℝ) := by
  have hKpos := sharp_sieveConstant_pos hK
  have hle : 1 / (2 * (K : ℝ)) ≤ 1 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨μ, φ, -, -, hdom, h0, hmom⟩ := exists_limit_of_pos hK hε
    have h := (add_inv_two_mul_le_lintegral_min hdom hKpos le_rfl h0).trans (hmom _)
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h
    linarith
  rw [div_le_iff₀ (by positivity)] at hle
  linarith

/-- The real algebra: below the smaller root `1 / (A + s)` of `2u² - 2Au + 1`, where
`s = √(A² - 2)`, the polynomial is positive. -/
private theorem quad_pos {A s u : ℝ} (hs : 0 ≤ s) (hs2 : s ^ 2 = A ^ 2 - 2) (hA : 0 < A + s)
    (hu : u < 1 / (A + s)) : 0 < 2 * u ^ 2 - 2 * A * u + 1 := by
  have hb : 1 / (A + s) = (A - s) / 2 := by
    rw [div_eq_div_iff hA.ne' two_ne_zero]
    nlinarith
  rw [hb] at hu
  have h1 : u - (A - s) / 2 < 0 := by linarith
  have h2 : u - (A + s) / 2 < 0 := by linarith
  have heq : 2 * u ^ 2 - 2 * A * u + 1 = 2 * ((u - (A - s) / 2) * (u - (A + s) / 2)) := by
    linear_combination (1 / 2 : ℝ) * hs2
  rw [heq]
  exact mul_pos two_pos (mul_pos_of_neg_of_neg h1 h2)

/-- Each threshold strictly below `b` is exceeded by the mass in `(0, 1)` of some weak limit. -/
private theorem exists_lt_limit_mass_Ioo_zero_one_sharp (hK : SieveBound K) {θ : ℝ}
    (hθ : θ < 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2))) :
    ∃ (μ : ProbabilityMeasure ℝ) (φ : ℕ → ℕ), Tendsto φ atTop atTop ∧
      Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ) ∧
      θ < (μ : Measure ℝ).real (Ioo 0 1) := by
  have hKpos := sharp_sieveConstant_pos hK
  have hhalf := half_le_of_sieveBound hK
  set A : ℝ := (K : ℝ) + 1 with hAdef
  set s : ℝ := Real.sqrt (A ^ 2 - 2) with hsdef
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hD : 0 ≤ A ^ 2 - 2 := by nlinarith
  have hs2 : s ^ 2 = A ^ 2 - 2 := Real.sq_sqrt hD
  have hAs : 0 < A + s := by linarith
  -- `b ≤ 1/2`, since `A + s ≥ 2`.
  have hs_half : 1 / 2 ≤ s := by
    rw [hsdef, Real.le_sqrt (by norm_num) hD]
    nlinarith
  have hb_half : 1 / (A + s) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith)
  set θ' := max θ 0 with hθ'def
  have hθ'0 : 0 ≤ θ' := le_max_right _ _
  have hθ'b : θ' < 1 / (A + s) := max_lt hθ (one_div_pos.mpr hAs)
  have hg := quad_pos hs hs2 hAs hθ'b
  set g := 2 * θ' ^ 2 - 2 * A * θ' + 1
  set ε := g / (4 * (K : ℝ)) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨μ, φ, hφ, hlim, hdom, h0, hmom⟩ := exists_limit_of_pos hK hε
  refine ⟨μ, φ, hφ, hlim, ?_⟩
  have hquad := sq_add_sq_le_of_lintegral_min_le hdom hKpos h0 (hmom _)
  rw [measureReal_def, measure_Ioo_zero_one_eq_Iio_one hφ hlim hdom,
    ← measureReal_def]
  set p := (μ : Measure ℝ).real (Iio 1)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have h2Kε : 2 * (K : ℝ) * ε = g / 2 := by
    rw [hεdef]
    field_simp
    ring
  by_contra! hpθ
  have hpθ' : p ≤ θ' := hpθ.trans (le_max_left _ _)
  -- `2p² - 2Ap + 1 ≥ g` on `0 ≤ p ≤ θ' ≤ 1/2`.
  have hmono : g ≤ 2 * p ^ 2 - 2 * A * p + 1 := by
    have : 0 ≤ (θ' - p) * (2 * A - 2 * (p + θ')) := by
      apply mul_nonneg (by linarith)
      linarith
    nlinarith
  nlinarith

/-- For every threshold below `1 / (K + 1 + √((K + 1)² - 2))`, arbitrarily long empirical
prefixes have a larger proportion of normalized gaps strictly between zero and one. -/
theorem frequently_lt_empiricalGapLaw_Ioo_zero_one_sharp (hK : SieveBound K) {θ : ℝ}
    (hθ : θ < 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2))) :
    ∃ᶠ N : ℕ in atTop, θ < (empiricalGapLaw N : Measure ℝ).real (Ioo 0 1) := by
  obtain ⟨μ, φ, hφ, hlim, hμ⟩ := exists_lt_limit_mass_Ioo_zero_one_sharp hK hθ
  have hfront : (μ : Measure ℝ) (frontier (Ioo 0 1)) = 0 := by
    apply le_antisymm ((le_smul_volume_of_sieveBound hK hφ hlim _).trans ?_) bot_le
    have hpair := ((finite_singleton (1 : ℝ)).insert 0).measure_zero volume
    simp [frontier_Ioo zero_lt_one, hpair]
  have hmass := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hfront
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmass
  exact hφ.frequently (hreal.eventually (Ioi_mem_nhds hμ)).frequently

/-- Given a sieve constant `K`, the limit points strictly between zero and one have Lebesgue
measure at least `b / K` with `b = 1 / (K + 1 + √((K + 1)² - 2))`. -/
theorem le_volume_limitPointSet_inter_Ioo_zero_one_sharp (hK : SieveBound K) :
    ENNReal.ofReal (1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) / K) ≤
      volume (_root_.Erdos5.limitPointSet ∩ Ioo 0 1) := by
  let S := _root_.Erdos5.limitPointSet ∩ Ioo 0 1
  have hfin : volume S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ioo])
      (measure_mono (show S ⊆ Ioo 0 1 from inter_subset_right))
  have hmass : 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) ≤ K * volume.real S := by
    apply le_of_forall_lt
    intro θ hθ
    obtain ⟨μ, φ, hφ, hlim, hμ⟩ := exists_lt_limit_mass_Ioo_zero_one_sharp hK hθ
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
  exact (div_le_iff₀ (sharp_sieveConstant_pos hK)).mpr (hmass.trans_eq (mul_comm _ _))

/-- The sharp constant strictly improves `1 / (2 (K + 1))` for every `K ≥ 0`. -/
theorem inv_two_mul_lt_sharp (K : ℝ≥0) :
    1 / (2 * ((K : ℝ) + 1)) < 1 / ((K : ℝ) + 1 + Real.sqrt (((K : ℝ) + 1) ^ 2 - 2)) := by
  have hA : 0 < (K : ℝ) + 1 := by positivity
  have hs : Real.sqrt (((K : ℝ) + 1) ^ 2 - 2) < (K : ℝ) + 1 :=
    (Real.sqrt_lt' hA).mpr (by linarith)
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

end ErdosSwarm.Erdos5
