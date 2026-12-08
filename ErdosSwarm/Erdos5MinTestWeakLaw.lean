import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak convergence on `[0, ∞)` from capped first moments

For a probability measure `ρ` on `ℝ` write `F ρ c = ∫ min c x₊ dρ`. For `c ≥ 0` and `h > 0` the
ramp `min (c + h) x₊ - min c x₊` lies between `h · 1[x ≥ c + h]` and `h · 1[x > c]`, so the
one-sided difference quotients of `F ρ` recover the upper tails `ρ (Ioi c)`.

Consequently, for probability measures supported on `[0, ∞)`:
* `F ρ` determines `ρ` (`eq_of_minTest_integral_eq`);
* `ν n → μ` weakly iff `F (ν n) c → F μ c` for every `c ≥ 0`
  (`tendsto_iff_forall_minTest_tendsto`). The min tests control the tails uniformly, which gives
  tightness; Prokhorov's theorem and uniqueness then identify every cluster point with `μ`.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ErdosSwarm.Erdos5

/-- The capped test function `x ↦ min c x₊`, bounded by `c`. -/
noncomputable def minTest (c : ℝ) (hc : 0 ≤ c) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min c (max x 0), by fun_prop⟩ c (by
    intro x y
    simp only [ContinuousMap.coe_mk]
    rw [Real.dist_eq, abs_le]
    constructor <;>
    · simp only [max_def, min_def]
      split_ifs <;> linarith)

theorem minTest_apply (c : ℝ) (hc : 0 ≤ c) (x : ℝ) : minTest c hc x = min c (max x 0) := rfl

/-- The ramp from `c` to `c + h` is at least `h` on `[c + h, ∞)`. -/
theorem indicator_Ici_le_ramp {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (x : ℝ) :
    (Ici (c + h)).indicator (fun _ => h) x ≤ min (c + h) (max x 0) - min c (max x 0) := by
  by_cases hx : x ∈ Ici (c + h)
  · rw [indicator_of_mem hx]
    simp only [mem_Ici] at hx
    rw [max_eq_left (by linarith), min_eq_left hx, min_eq_left (by linarith)]
    linarith
  · rw [indicator_of_notMem hx, sub_nonneg]
    exact min_le_min_right _ (by linarith)

/-- The ramp from `c ≥ 0` to `c + h` is at most `h`, and vanishes on `(-∞, c]`. -/
theorem ramp_le_indicator_Ioi {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) (x : ℝ) :
    min (c + h) (max x 0) - min c (max x 0) ≤ (Ioi c).indicator (fun _ => h) x := by
  by_cases hx : x ∈ Ioi c
  · rw [indicator_of_mem hx]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  · rw [indicator_of_notMem hx]
    simp only [mem_Ioi, not_lt] at hx
    simp only [max_def, min_def]
    split_ifs <;> linarith

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]

/-- Difference quotients of `c ↦ ∫ min c x₊ dρ` are squeezed between two tails. -/
theorem measureReal_Ici_le_minTest_sub {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) :
    h * ρ.real (Ici (c + h)) ≤
      ∫ x, min (c + h) (max x 0) ∂ρ - ∫ x, min c (max x 0) ∂ρ := by
  have h1 : Integrable (fun x => min (c + h) (max x 0)) ρ :=
    (minTest (c + h) (by linarith)).integrable ρ
  have h2 : Integrable (fun x => min c (max x 0)) ρ := (minTest c hc).integrable ρ
  rw [← integral_sub h1 h2, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ici]
  exact integral_mono ((integrable_const h).indicator measurableSet_Ici) (h1.sub h2)
    (indicator_Ici_le_ramp hc hh)

theorem minTest_sub_le_measureReal_Ioi {c h : ℝ} (hc : 0 ≤ c) (hh : 0 < h) :
    ∫ x, min (c + h) (max x 0) ∂ρ - ∫ x, min c (max x 0) ∂ρ ≤ h * ρ.real (Ioi c) := by
  have h1 : Integrable (fun x => min (c + h) (max x 0)) ρ :=
    (minTest (c + h) (by linarith)).integrable ρ
  have h2 : Integrable (fun x => min c (max x 0)) ρ := (minTest c hc).integrable ρ
  rw [← integral_sub h1 h2, mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ioi]
  exact integral_mono (h1.sub h2) ((integrable_const h).indicator measurableSet_Ioi)
    (ramp_le_indicator_Ioi hc hh)

/-- If the capped first moments of `ρ₁` and `ρ₂` agree, so do their upper tails beyond `c ≥ 0`. -/
theorem measure_Ioi_le_of_minTest_integral_eq {ρ₁ ρ₂ : Measure ℝ} [IsFiniteMeasure ρ₁]
    [IsFiniteMeasure ρ₂]
    (h : ∀ c, 0 ≤ c → ∫ x, min c (max x 0) ∂ρ₁ = ∫ x, min c (max x 0) ∂ρ₂) {c : ℝ}
    (hc : 0 ≤ c) : ρ₁ (Ioi c) ≤ ρ₂ (Ioi c) := by
  have hU : Ioi c = ⋃ m : ℕ, Ici (c + 1 / ((m : ℝ) + 1)) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ici]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have : 0 < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have hmono : Monotone fun m : ℕ => Ici (c + 1 / ((m : ℝ) + 1)) := fun m m' hmm' =>
    Ici_subset_Ici.mpr (by linarith [Nat.one_div_le_one_div (α := ℝ) hmm'])
  rw [hU, hmono.measure_iUnion, ← hU]
  refine iSup_le fun m => ?_
  have hh : 0 < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
  have h1 := measureReal_Ici_le_minTest_sub (ρ := ρ₁) hc hh
  have h2 := minTest_sub_le_measureReal_Ioi (ρ := ρ₂) hc hh
  rw [h c hc, h _ (by linarith)] at h1
  have h3 : ρ₁.real (Ici (c + 1 / ((m : ℝ) + 1))) ≤ ρ₂.real (Ioi c) :=
    le_of_mul_le_mul_left (h1.trans h2) hh
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp h3

/-- **Uniqueness.** Probability measures on `[0, ∞)` are determined by `c ↦ ∫ min c x₊`. -/
theorem eq_of_minTest_integral_eq {ρ₁ ρ₂ : Measure ℝ} [IsProbabilityMeasure ρ₁]
    [IsProbabilityMeasure ρ₂] (h₁ : ρ₁ (Iio 0) = 0) (h₂ : ρ₂ (Iio 0) = 0)
    (h : ∀ c, 0 ≤ c → ∫ x, min c (max x 0) ∂ρ₁ = ∫ x, min c (max x 0) ∂ρ₂) : ρ₁ = ρ₂ := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rcases lt_or_ge a 0 with ha | ha
  · rw [measure_mono_null (Iic_subset_Iio.mpr ha) h₁, measure_mono_null (Iic_subset_Iio.mpr ha) h₂]
  · rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi,
      le_antisymm (measure_Ioi_le_of_minTest_integral_eq h ha)
        (measure_Ioi_le_of_minTest_integral_eq (fun c hc => (h c hc).symm) ha)]

/-- **Forward direction.** Weak convergence gives convergence of every capped first moment. -/
theorem tendsto_minTest_integral_of_tendsto {γ : Type*} {L : Filter γ}
    {ν : γ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hν : Tendsto ν L (𝓝 μ))
    {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun i => ∫ x, min c (max x 0) ∂(ν i : Measure ℝ)) L
      (𝓝 (∫ x, min c (max x 0) ∂(μ : Measure ℝ))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) (minTest c hc)

/-- The upper tail of a probability measure on `ℝ` vanishes at infinity. -/
theorem tendsto_measure_Ioi_sub_one_atTop (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun r : ℝ => μ (Ioi (r - 1))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun r : ℝ => Ioi (r - 1))
    (fun _ => measurableSet_Ioi.nullMeasurableSet)
    (fun r r' hrr' => Ioi_subset_Ioi (by linarith)) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ r : ℝ, Ioi (r - 1)) = ∅ := by
    ext x
    simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨x + 1, by linarith⟩
  rwa [hempty, measure_empty] at h

/-- Convergence of all capped first moments makes a sequence of laws on `[0, ∞)` tight. -/
theorem isTightMeasureSet_range_of_forall_minTest_tendsto {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hν0 : ∀ n, (ν n : Measure ℝ) (Iio 0) = 0)
    (h : ∀ c, 0 ≤ c → Tendsto (fun n => ∫ x, min c (max x 0) ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, min c (max x 0) ∂(μ : Measure ℝ)))) :
    IsTightMeasureSet (range fun n => (ν n : Measure ℝ)) := by
  refine isTightMeasureSet_range_of_tendsto_limsup_measure_norm_gt ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_measure_Ioi_sub_one_atTop (μ : Measure ℝ)) (Eventually.of_forall fun _ => zero_le)
    ?_
  filter_upwards [eventually_ge_atTop 1] with r hr
  set G : ProbabilityMeasure ℝ → ℝ := fun ρ =>
    ∫ x, min r (max x 0) ∂(ρ : Measure ℝ) - ∫ x, min (r - 1) (max x 0) ∂(ρ : Measure ℝ)
  have hr1 : 0 ≤ r - 1 := by linarith
  -- Each tail is bounded by the ramp from `r - 1` to `r`.
  have hbound : ∀ n, (ν n : Measure ℝ) {x | r < ‖x‖} ≤ ENNReal.ofReal (G (ν n)) := by
    intro n
    have hsub : {x : ℝ | r < ‖x‖} ⊆ Ici (r - 1 + 1) ∪ Iio 0 := by
      intro x hx
      change r < ‖x‖ at hx
      rw [Real.norm_eq_abs] at hx
      simp only [mem_union, mem_Ici, mem_Iio, sub_add_cancel]
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0] at hx
        exact Or.inl hx.le
      · exact Or.inr hx0
    have hm := measureReal_Ici_le_minTest_sub (ρ := (ν n : Measure ℝ)) hr1 one_pos
    rw [one_mul, sub_add_cancel] at hm
    calc (ν n : Measure ℝ) {x | r < ‖x‖} ≤ (ν n : Measure ℝ) (Ici (r - 1 + 1) ∪ Iio 0) :=
          measure_mono hsub
      _ ≤ (ν n : Measure ℝ) (Ici (r - 1 + 1)) + (ν n : Measure ℝ) (Iio 0) := measure_union_le _ _
      _ = ENNReal.ofReal ((ν n : Measure ℝ).real (Ici r)) := by
          rw [hν0, add_zero, sub_add_cancel, ofReal_measureReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (G (ν n)) := ENNReal.ofReal_le_ofReal hm
  have hG : Tendsto (fun n => ENNReal.ofReal (G (ν n))) atTop (𝓝 (ENNReal.ofReal (G μ))) :=
    ENNReal.tendsto_ofReal ((h r (by linarith)).sub (h (r - 1) hr1))
  calc limsup (fun n => (ν n : Measure ℝ) {x | r < ‖x‖}) atTop
      ≤ limsup (fun n => ENNReal.ofReal (G (ν n))) atTop :=
        limsup_le_limsup (Eventually.of_forall hbound)
    _ = ENNReal.ofReal (G μ) := hG.limsup_eq
    _ ≤ ENNReal.ofReal ((μ : Measure ℝ).real (Ioi (r - 1))) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := minTest_sub_le_measureReal_Ioi (ρ := (μ : Measure ℝ)) hr1 one_pos
        rw [one_mul, sub_add_cancel] at this
        exact this
    _ = (μ : Measure ℝ) (Ioi (r - 1)) := ofReal_measureReal (measure_ne_top _ _)

/-- **Reverse direction.** For laws on `[0, ∞)`, convergence of every capped first moment
`∫ min c x₊` with `c ≥ 0` implies weak convergence. -/
theorem tendsto_of_forall_minTest_tendsto {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hν0 : ∀ n, (ν n : Measure ℝ) (Iio 0) = 0)
    (hμ0 : (μ : Measure ℝ) (Iio 0) = 0)
    (h : ∀ c, 0 ≤ c → Tendsto (fun n => ∫ x, min c (max x 0) ∂(ν n : Measure ℝ)) atTop
      (𝓝 (∫ x, min c (max x 0) ∂(μ : Measure ℝ)))) :
    Tendsto ν atTop (𝓝 μ) := by
  have hcpt : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert isTightMeasureSet_range_of_forall_minTest_tendsto hν0 h using 1
    ext ρ
    simp
  refine hcpt.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n)) fun ρ _ hρ => ?_
  obtain ⟨ψ, hψ, hlim⟩ := hρ.tendsto_subseq
  have hρ0 : (ρ : Measure ℝ) (Iio 0) = 0 := by
    have hle :=
      ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim (isOpen_Iio (a := (0 : ℝ)))
    simp only [Function.comp_apply, hν0, liminf_const] at hle
    exact nonpos_iff_eq_zero.mp hle
  refine ProbabilityMeasure.toMeasure_injective (eq_of_minTest_integral_eq hρ0 hμ0 fun c hc => ?_)
  exact tendsto_nhds_unique (tendsto_minTest_integral_of_tendsto hlim hc)
    ((h c hc).comp hψ.tendsto_atTop)

/-- **Characterization.** For probability laws on `[0, ∞)`, weak convergence is equivalent to
convergence of `∫ min c x₊` for every `c ≥ 0`. -/
theorem tendsto_iff_forall_minTest_tendsto {ν : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hν0 : ∀ n, (ν n : Measure ℝ) (Iio 0) = 0)
    (hμ0 : (μ : Measure ℝ) (Iio 0) = 0) :
    Tendsto ν atTop (𝓝 μ) ↔ ∀ c, 0 ≤ c →
      Tendsto (fun n => ∫ x, min c (max x 0) ∂(ν n : Measure ℝ)) atTop
        (𝓝 (∫ x, min c (max x 0) ∂(μ : Measure ℝ))) :=
  ⟨fun hν _ hc => tendsto_minTest_integral_of_tendsto hν hc,
    tendsto_of_forall_minTest_tendsto hν0 hμ0⟩

end ErdosSwarm.Erdos5
