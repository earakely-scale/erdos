import ErdosSwarm.Erdos5WeakLimitSupport
import Mathlib.Probability.CDF

/-!
# Erdős #5: Erdős–Ricci from a sieve upper bound on the gap distribution

Erdős and Ricci showed that the limit points of `(p_{n+1} - p_n) / log n` have positive Lebesgue
measure. The arithmetic input is a sieve upper bound: eventually at most a proportion
`K (b - a) + η` of the indices have normalized gap in `(a, b)`. This file proves the
measure-theoretic half, taking that bound as a hypothesis (`SieveBound K`).

A weak limit `μ` of the empirical gap laws then satisfies `μ ≤ K • volume`. The comparison on
intervals passes to all Borel sets through the Stieltjes function `x ↦ K x - F_μ(x)`. Since `μ`
gives mass one to `limitPointSet`, that set has Lebesgue measure at least `1 / K`. The sieve
bound itself is not proved here.
-/

open Filter MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace ErdosSwarm.Erdos5

/-- A probability measure on `ℝ` with `μ (a, b] ≤ K (b - a)` for all `a < b` is at most
`K • volume`. -/
theorem le_smul_volume_of_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : ℝ≥0}
    (h : ∀ a b : ℝ, a < b → μ (Ioc a b) ≤ ENNReal.ofReal (K * (b - a))) :
    μ ≤ K • (volume : Measure ℝ) := by
  have hF : ∀ a b : ℝ, a < b → cdf μ b - cdf μ a ≤ K * (b - a) := by
    intro a b hab
    have h1 := h a b hab
    rw [← measure_cdf (μ := μ), StieltjesFunction.measure_Ioc] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by nlinarith [K.2])).mp h1
  let G : StieltjesFunction ℝ :=
    { toFun := fun x => K * x - cdf μ x
      mono' := by
        intro a b hab
        rcases hab.lt_or_eq with hab | rfl
        · have := hF a b hab
          simp only
          nlinarith
        · exact le_rfl
      right_continuous' := fun x =>
        ((continuous_const.mul continuous_id).continuousWithinAt).sub
          ((cdf μ).right_continuous x) }
  have hsum : K • StieltjesFunction.id = cdf μ + G := by
    ext x
    show (K : ℝ) * x = cdf μ x + (K * x - cdf μ x)
    ring
  calc μ = (cdf μ).measure := (measure_cdf (μ := μ)).symm
    _ ≤ (cdf μ).measure + G.measure := Measure.le_add_right le_rfl
    _ = (cdf μ + G).measure := (StieltjesFunction.measure_add _ _).symm
    _ = K • (volume : Measure ℝ) := by
      rw [← hsum, StieltjesFunction.measure_smul, ← Real.volume_eq_stieltjes_id]

/-- The sieve-type hypothesis: for `a < b` and every `η > 0`, eventually at most a proportion
`K (b - a) + η` of the indices `n < N + 1` have normalized gap in `(a, b)`. -/
def SieveBound (K : ℝ≥0) : Prop :=
  ∀ a b : ℝ, a < b → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
    (empiricalGapLaw N : Measure ℝ).real (Ioo a b) ≤ K * (b - a) + η

variable {K : ℝ≥0} {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ}

/-- Under the sieve bound, every weak limit of the empirical gap laws gives each open interval
mass at most `K (b - a)`. -/
theorem measure_Ioo_le_of_sieveBound (hK : SieveBound K)
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    {a b : ℝ} (hab : a < b) :
    (μ : Measure ℝ) (Ioo a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  have hev : ∀ᶠ k in atTop, (empiricalGapLaw (φ k) : Measure ℝ) (Ioo a b) ≤
      ENNReal.ofReal (K * (b - a)) + η := by
    refine (hφ.eventually (hK a b hab η (by exact_mod_cast hη))).mono fun k hk => ?_
    rw [← ofReal_measureReal]
    calc ENNReal.ofReal ((empiricalGapLaw (φ k) : Measure ℝ).real (Ioo a b))
        ≤ ENNReal.ofReal (K * (b - a) + η) := ENNReal.ofReal_le_ofReal hk
      _ ≤ ENNReal.ofReal (K * (b - a)) + ENNReal.ofReal η := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (K * (b - a)) + η := by rw [ENNReal.ofReal_coe_nnreal]
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (G := Ioo a b) isOpen_Ioo).trans
    (liminf_le_of_frequently_le' hev.frequently)

/-- Under the sieve bound, every weak limit of the empirical gap laws gives each half-open
interval mass at most `K (b - a)`. -/
theorem measure_Ioc_le_of_sieveBound (hK : SieveBound K)
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    {a b : ℝ} (hab : a < b) :
    (μ : Measure ℝ) (Ioc a b) ≤ ENNReal.ofReal (K * (b - a)) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  set t : ℝ := η / (K + 1) with ht
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have htpos : 0 < t := by positivity
  have hKt : (K : ℝ) * t ≤ η := by
    rw [ht, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [K.2]
  calc (μ : Measure ℝ) (Ioc a b) ≤ (μ : Measure ℝ) (Ioo a (b + t)) :=
        measure_mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    _ ≤ ENNReal.ofReal (K * (b + t - a)) :=
        measure_Ioo_le_of_sieveBound hK hφ hμ (by linarith)
    _ ≤ ENNReal.ofReal (K * (b - a)) + ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by nlinarith [K.2]) hη'.le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = ENNReal.ofReal (K * (b - a)) + η := by rw [ENNReal.ofReal_coe_nnreal]

/-- Under the sieve bound, every weak limit of the empirical gap laws is at most
`K • volume`. -/
theorem le_smul_volume_of_sieveBound (hK : SieveBound K)
    (hφ : Tendsto φ atTop atTop) (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) ≤ K • (volume : Measure ℝ) :=
  le_smul_volume_of_Ioc fun _ _ hab => measure_Ioc_le_of_sieveBound hK hφ hμ hab

/-- Under the sieve bound, `1 ≤ K · volume limitPointSet`. -/
theorem one_le_mul_volume_limitPointSet_of_sieveBound (hK : SieveBound K) :
    1 ≤ (K : ℝ≥0∞) * volume _root_.Erdos5.limitPointSet := by
  obtain ⟨μ, ψ, hψ, hlim⟩ := exists_tendsto_empiricalGapLaw_subseq id
  have hψ' : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hlim' : Tendsto (fun k => empiricalGapLaw (ψ k)) atTop (𝓝 μ) := hlim
  calc (1 : ℝ≥0∞) = (μ : Measure ℝ) _root_.Erdos5.limitPointSet :=
        (measure_limitPointSet_eq_one hψ' hlim').symm
    _ ≤ (K • (volume : Measure ℝ)) _root_.Erdos5.limitPointSet :=
        Measure.le_iff'.mp (le_smul_volume_of_sieveBound hK hψ' hlim') _
    _ = (K : ℝ≥0∞) * volume _root_.Erdos5.limitPointSet := Measure.coe_nnreal_smul_apply _ _ _

/-- Under the sieve bound, `limitPointSet` has Lebesgue measure at least `1 / K`. -/
theorem inv_le_volume_limitPointSet_of_sieveBound (hK : SieveBound K) :
    (K : ℝ≥0∞)⁻¹ ≤ volume _root_.Erdos5.limitPointSet := by
  have h1 := one_le_mul_volume_limitPointSet_of_sieveBound hK
  have hK0 : (K : ℝ≥0∞) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at h1
    exact absurd h1 (by norm_num)
  calc (K : ℝ≥0∞)⁻¹ = (K : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (K : ℝ≥0∞)⁻¹ * ((K : ℝ≥0∞) * volume _root_.Erdos5.limitPointSet) :=
        mul_le_mul_right h1 _
    _ = volume _root_.Erdos5.limitPointSet := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 ENNReal.coe_ne_top, one_mul]

/-- **Conditional Erdős–Ricci.** A sieve upper bound on the empirical gap distribution implies
FC `erdos_5.variants.erdos_ricci`. -/
theorem erdos_ricci_of_sieveBound (hK : SieveBound K) :
    type_of% @_root_.Erdos5.erdos_5.variants.erdos_ricci := by
  refine pos_iff_ne_zero.mpr fun h0 => ?_
  have h1 := one_le_mul_volume_limitPointSet_of_sieveBound hK
  rw [h0, mul_zero] at h1
  exact absurd h1 (by norm_num)

end ErdosSwarm.Erdos5
