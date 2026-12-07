import ErdosSwarm.Erdos5EmpiricalLaw
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Probability.Distributions.Exponential

/-!
# Weak limits of the empirical gap laws are carried by the limit points

Let `μ` be a weak limit of `empiricalGapLaw (φ k)` along prefix lengths `φ k → ∞`. A point
outside `limitPointSet` has a ball that only finitely many normalized gaps enter. That ball
therefore has empirical mass at most `n₀ / (N + 1)`, and by the portmanteau theorem it is
`μ`-null. Consequently the support of `μ` lies in `limitPointSet`, and `μ` gives it mass one.

If some such `μ` charges every interval in `[0, ∞)`, Erdős #5 follows. This holds in particular
for the exponential law of mean one, the distribution predicted by Gallagher's heuristic. That
is a conditional statement only: the convergence is a hypothesis here.
-/

open Filter MeasureTheory Set Metric
open scoped Classical ENNReal Topology

namespace ErdosSwarm.Erdos5

/-- Outside the limit points, some ball is entered by only finitely many normalized gaps. -/
theorem exists_ball_eventually_notMem {x : ℝ} (hx : x ∉ _root_.Erdos5.limitPointSet) :
    ∃ ε > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, _root_.Erdos5.normalizedGap n ∉ ball x ε := by
  have hx' : ¬ MapClusterPt x atTop _root_.Erdos5.normalizedGap := hx
  rw [mapClusterPt_iff_frequently] at hx'
  push Not at hx'
  obtain ⟨s, hs, hev⟩ := hx'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  exact ⟨ε, hε, n₀, fun n hn hmem => hn₀ n hn (hball hmem)⟩

/-- A ball entered only by gaps of index below `n₀` has empirical mass at most
`n₀ / (N + 1)`. -/
theorem empiricalGapLaw_ball_le {x ε : ℝ} {n₀ : ℕ}
    (h : ∀ n ≥ n₀, _root_.Erdos5.normalizedGap n ∉ ball x ε) (N : ℕ) :
    (empiricalGapLaw N : Measure ℝ) (ball x ε) ≤ ENNReal.ofReal (n₀ / (N + 1)) := by
  rw [empiricalGapLaw_apply N measurableSet_ball]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : ((Finset.range (N + 1)).filter fun n => _root_.Erdos5.normalizedGap n ∈ ball x ε)
      ⊆ Finset.range n₀ := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    exact Finset.mem_range.mpr (lt_of_not_ge fun h' => h n h' hn.2)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range n₀).le

variable {φ : ℕ → ℕ} {μ : ProbabilityMeasure ℝ}

/-- Along a weakly convergent sequence of empirical laws, every ball around a point outside
`limitPointSet` that the gaps eventually avoid is null for the limit. -/
theorem measure_ball_eq_zero_of_tendsto (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) {x ε : ℝ} {n₀ : ℕ}
    (h : ∀ n ≥ n₀, _root_.Erdos5.normalizedGap n ∉ ball x ε) :
    (μ : Measure ℝ) (ball x ε) = 0 := by
  have hlim : Tendsto (fun k => ENNReal.ofReal ((n₀ : ℝ) / ((φ k : ℕ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (n₀ : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat (n₀ : ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, Nat.cast_add_one] using this
    simpa using ENNReal.tendsto_ofReal (h1.comp hφ)
  refine nonpos_iff_eq_zero.mp ?_
  calc (μ : Measure ℝ) (ball x ε)
      ≤ atTop.liminf fun k => (empiricalGapLaw (φ k) : Measure ℝ) (ball x ε) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_ball
    _ ≤ atTop.liminf fun k => ENNReal.ofReal ((n₀ : ℝ) / ((φ k : ℕ) + 1)) :=
        liminf_le_liminf (Eventually.of_forall fun k => empiricalGapLaw_ball_le h (φ k))
    _ = 0 := hlim.liminf_eq

/-- **Support.** Every point in the support of a weak limit of empirical gap laws is a limit
point of the normalized gaps. -/
theorem support_subset_limitPointSet (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ).support ⊆ _root_.Erdos5.limitPointSet := by
  intro x hx
  by_contra hnot
  obtain ⟨ε, hε, n₀, h⟩ := exists_ball_eventually_notMem hnot
  have hpos := (Measure.mem_support_iff_forall x).mp hx _ (ball_mem_nhds x hε)
  rw [measure_ball_eq_zero_of_tendsto hφ hμ h] at hpos
  exact lt_irrefl _ hpos

/-- The same statement with balls: if every ball around `x` has positive limit mass, then `x`
is a limit point. -/
theorem mem_limitPointSet_of_forall_ball_pos (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) {x : ℝ}
    (hx : ∀ ε > 0, 0 < (μ : Measure ℝ) (ball x ε)) : x ∈ _root_.Erdos5.limitPointSet := by
  by_contra hnot
  obtain ⟨ε, hε, n₀, h⟩ := exists_ball_eventually_notMem hnot
  have hpos := hx ε hε
  rw [measure_ball_eq_zero_of_tendsto hφ hμ h] at hpos
  exact lt_irrefl _ hpos

/-- A weak limit of empirical gap laws gives no mass to the complement of the limit points. -/
theorem measure_compl_limitPointSet_eq_zero (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) _root_.Erdos5.limitPointSetᶜ = 0 := by
  apply measure_null_of_locally_null
  intro x hx
  obtain ⟨ε, hε, n₀, h⟩ := exists_ball_eventually_notMem hx
  exact ⟨ball x ε, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hε),
    measure_ball_eq_zero_of_tendsto hφ hμ h⟩

/-- A weak limit of empirical gap laws is a probability law carried by the limit points. -/
theorem measure_limitPointSet_eq_one (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) _root_.Erdos5.limitPointSet = 1 :=
  (prob_compl_eq_zero_iff _root_.Erdos5.isClosed_limitPointSet.measurableSet).mp
    (measure_compl_limitPointSet_eq_zero hφ hμ)

/-- **Conditional #5.** If some weak limit of empirical gap laws charges every open interval in
`[0, ∞)`, then every `C ≥ 0` is a limit point, which is FC `erdos_5`. -/
theorem erdos_5_of_tendsto_of_forall_Ioo_pos (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (hpos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < (μ : Measure ℝ) (Ioo a b)) :
    type_of% @_root_.Erdos5.erdos_5 := by
  intro C hC
  rw [← _root_.Erdos5.mem_limitPointSet_iff]
  refine mem_limitPointSet_of_forall_ball_pos hφ hμ fun ε hε => ?_
  refine (hpos C (C + ε) hC (by linarith)).trans_le (measure_mono fun y hy => ?_)
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- The exponential law of mean one charges every open interval in `[0, ∞)`. -/
theorem expMeasure_one_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < ProbabilityTheory.expMeasure 1 (Ioo a b) := by
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ measurableSet_Ioo]
  calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-b)) * volume (Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.mul_pos (by simp [Real.exp_pos]) (by simp [hab])
    _ = ∫⁻ _ in Ioo a b, ENNReal.ofReal (Real.exp (-b)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Ioo a b, ProbabilityTheory.gammaPDF 1 1 x := by
        refine setLIntegral_mono' measurableSet_Ioo fun x hx => ?_
        have hx0 : 0 ≤ x := ha.trans hx.1.le
        change _ ≤ ProbabilityTheory.exponentialPDF 1 x
        rw [ProbabilityTheory.exponentialPDF_of_nonneg hx0]
        apply ENNReal.ofReal_le_ofReal
        rw [one_mul, one_mul]
        exact Real.exp_le_exp.mpr (by linarith [hx.2])

/-- **Gallagher-type conditional.** If along some prefix lengths `φ k → ∞` the empirical gap
laws converge weakly to the exponential law of mean one, then FC `erdos_5` holds. -/
theorem erdos_5_of_tendsto_expMeasure (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun k => empiricalGapLaw (φ k)) atTop (𝓝 μ))
    (hexp : (μ : Measure ℝ) = ProbabilityTheory.expMeasure 1) :
    type_of% @_root_.Erdos5.erdos_5 :=
  erdos_5_of_tendsto_of_forall_Ioo_pos hφ hμ fun a b ha hab => by
    rw [hexp]
    exact expMeasure_one_Ioo_pos ha hab

end ErdosSwarm.Erdos5
