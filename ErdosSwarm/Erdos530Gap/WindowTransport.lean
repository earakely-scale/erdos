import ErdosSwarm.Erdos530Gap.WindowDensity

/-!
# Moving the atoms of a Sidon seed

For a bounded monotone function `g`, movement by at most `l` costs at most the
oscillation `g(v+l) - g(v-l)` at the new position. Its integral is at most
`2*l` times the range of `g`, by cancellation of the translated intervals.
Cauchy–Schwarz then bounds the cost against the smoothed density. This version
of the variation argument also applies to step functions at the query point.
-/

namespace ErdosSwarm.Erdos530Gap.WindowAnalysis

open Finset MeasureTheory

noncomputable section

theorem product_integrable {f g : ℝ → ℝ} (hf : MemLp f ⊤ unitVolume)
    (hg : MemLp g ⊤ unitVolume) : Integrable (fun v => f v * g v) unitVolume :=
  (hg.mul' (r := ⊤) hf).integrable le_top

theorem product_cauchy {f g : ℝ → ℝ} (hf : MemLp f ⊤ unitVolume) (hg : MemLp g ⊤ unitVolume) :
    |∫ v, f v * g v ∂unitVolume| ≤
      Real.sqrt ((∫ v, f v ^ 2 ∂unitVolume) * ∫ v, g v ^ 2 ∂unitVolume) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (hf.mono_exponent le_top) (hg.mono_exponent le_top)
  calc
    _ ≤ ∫ v, |f v * g v| ∂unitVolume := abs_integral_le_integral_abs
    _ ≤ _ := by
      simpa only [abs_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (integral_nonneg (fun v => sq_nonneg (f v)))] using h

/-- Smoothed integral minus the original atomic average. -/
def bias (M : ℕ) (S : Finset ℕ) (l : ℝ) (G : ℝ → ℝ) : ℝ :=
  (∫ v, density M S l v * G v ∂unitVolume) - atom M S G

theorem bias_add (M : ℕ) (S : Finset ℕ) (l : ℝ) {F G : ℝ → ℝ}
    (hF : MemLp F ⊤ unitVolume) (hG : MemLp G ⊤ unitVolume) :
    bias M S l (fun y => F y + G y) = bias M S l F + bias M S l G := by
  simp only [bias, atom, mul_add, sum_add_distrib,
    integral_add (product_integrable (density_mem M S l) hF) (product_integrable (density_mem M S l) hG)]
  ring

theorem bias_sub (M : ℕ) (S : Finset ℕ) (l : ℝ) {F G : ℝ → ℝ}
    (hF : MemLp F ⊤ unitVolume) (hG : MemLp G ⊤ unitVolume) :
    bias M S l (fun y => F y - G y) = bias M S l F - bias M S l G := by
  simp only [bias, atom, mul_sub, sum_sub_distrib,
    integral_sub (product_integrable (density_mem M S l) hF) (product_integrable (density_mem M S l) hG)]
  ring

theorem bias_scale (M : ℕ) (S : Finset ℕ) (l c : ℝ) (G : ℝ → ℝ) :
    bias M S l (fun y => c * G y) = c * bias M S l G := by
  simp only [bias, atom, ← mul_sum, mul_left_comm (density M S l _) c, integral_const_mul]
  ring

theorem bias_congr {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) (l : ℝ) {F G : ℝ → ℝ}
    (h : Set.EqOn F G (Set.Icc 0 1)) : bias M S l F = bias M S l G := by
  unfold bias atom
  congr 1
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with y hy
    rw [h (Set.Ioc_subset_Icc_self hy)]
  · rw [sum_congr rfl fun i hi => h (position_mem (hS hi))]

theorem bounded_mem {G : ℝ → ℝ} {V : ℝ} (hm : Measurable G) (hg : ∀ y, 0 ≤ G y ∧ G y ≤ V) :
    MemLp G ⊤ unitVolume :=
  MemLp.of_bound hm.aestronglyMeasurable V (ae_of_all _ fun y => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg y).1] using (hg y).2)

private lemma bias_le_osc {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {l : ℝ} (hl : 0 < l)
    {G O : ℝ → ℝ} (hG : MemLp G ⊤ unitVolume) (hO : MemLp O ⊤ unitVolume)
    (hlocal : ∀ i ∈ S, ∀ v ∈ spread l (Row.position M i), |G v - G (Row.position M i)| ≤ O v) :
    |bias M S l G| ≤ ∫ v, density M S l v * O v ∂unitVolume := by
  let A (i : ℕ) := spread l (Row.position M i)
  let D (i : ℕ) (v : ℝ) := G v - G (Row.position M i)
  let c := (1 + l) / (Real.sqrt M * l)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hp : 0 < 1 + l := by linarith
  have restrict {F : ℝ → ℝ} (hF : MemLp F ⊤ unitVolume) {i : ℕ} (hi : i ∈ S) :
      IntegrableOn F (A i) := IntegrableOn.mono_set (hF.integrable le_top) (spread_subset hl (position_mem (hS hi)))
  have hD {i : ℕ} (hi : i ∈ S) : IntegrableOn (D i) (A i) :=
    restrict (hG.sub (memLp_const _)) hi
  have expand {i : ℕ} (hi : i ∈ S) : (∫ v in A i, D i v) =
      (∫ v in A i, G v) - l / (1 + l) * G (Row.position M i) := by
    rw [show D i = (fun v => G v - G (Row.position M i)) from rfl,
      integral_sub (restrict hG hi) (restrict (memLp_const _) hi), setIntegral_const,
      show volume.real (A i) = _ from Real.volume_real_Ioc, spread_length, max_eq_left (div_nonneg hl.le hp.le), smul_eq_mul]
  have he : bias M S l G = c * ∑ i ∈ S, ∫ v in A i, D i v := by
    rw [bias, density_test hS hl (hG.integrable le_top), sum_congr rfl (fun i hi => expand hi),
      sum_sub_distrib, ← mul_sum]
    dsimp only [c, A, atom]
    field_simp
  rw [he, abs_mul, abs_of_nonneg hc, density_test hS hl (hO.integrable le_top)]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  exact abs_integral_le_integral_abs.trans <|
    setIntegral_mono_on (hD hi).abs (restrict hO hi) measurableSet_Ioc (hlocal i hi)

private lemma oscillation_integral {G : ℝ → ℝ} (hG : Monotone G) {V l : ℝ}
    (hV : ∀ y, 0 ≤ G y ∧ G y ≤ V) (hl : 0 < l) :
    (∫ v, G (v + l) - G (v - l) ∂unitVolume) ≤ 2 * l * V := by
  have plus : Monotone (fun v : ℝ => G (v + l)) := fun _ _ h => hG (by linarith)
  have minus : Monotone (fun v : ℝ => G (v - l)) := fun _ _ h => hG (sub_le_sub_right h _)
  rw [unit_integral, intervalIntegral.integral_sub (plus.intervalIntegrable ..) (minus.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right, zero_add, zero_sub]
  have intG (a b : ℝ) : IntervalIntegrable G volume a b := hG.intervalIntegrable
  have split1 := intervalIntegral.integral_add_adjacent_intervals (intG l (1 - l))
    (intG (1 - l) (1 + l))
  have split2 := intervalIntegral.integral_add_adjacent_intervals (intG (-l) l)
    (intG l (1 - l))
  have left := intervalIntegral.integral_nonneg_of_forall (μ := volume) (a := -l) (b := l)
    (by linarith) (fun y => (hV y).1)
  have right := intervalIntegral.integral_mono_on (by linarith : 1 - l ≤ 1 + l)
    (intG _ _) (show IntervalIntegrable (fun _ : ℝ => V) volume _ _ from intervalIntegrable_const) (fun y _ => (hV y).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at right
  linarith only [split1, split2, left, right]

/-- The cost of moving one bounded monotone component, including endpoint jumps. -/
theorem bias_monotone {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {τ : ℝ} (hτ : 0 < τ)
    (hκ : S.card / Real.sqrt M ≤ 1) {G : ℝ → ℝ} {V : ℝ} (hG : Monotone G)
    (hV : ∀ y, 0 ≤ G y ∧ G y ≤ V)
    (hE : (∫ v, (density M S (τ / 10 ^ 10) v - S.card / Real.sqrt M) ^ 2 ∂unitVolume) ≤ (2001 / 1000) * τ) :
    |bias M S (τ / 10 ^ 10) G| ≤ V * (2 * (1 / 100000 : ℝ) ^ 2 + 3 / 100000) * τ := by
  let l := τ / 10 ^ 10
  let κ := S.card / Real.sqrt M
  let f := density M S l
  let O (v : ℝ) := G (v + l) - G (v - l)
  have hl : 0 < l := by dsimp [l]; positivity
  have hp : 0 < 1 + l := by linarith
  have hV0 := (hV 0).1.trans (hV 0).2
  have hO (v : ℝ) : 0 ≤ O v ∧ O v ≤ V :=
    ⟨sub_nonneg.mpr (hG (by linarith)), (sub_le_self _ (hV _).1).trans (hV _).2⟩
  have oMem : MemLp O ⊤ unitVolume := bounded_mem
    ((hG.measurable.comp (measurable_id.add_const l)).sub
      (hG.measurable.comp (measurable_id.sub_const l))) hO
  have localBound {i : ℕ} (hi : i ∈ S) {v : ℝ} (hv : v ∈ spread l (Row.position M i)) :
      |G v - G (Row.position M i)| ≤ O v := by
    let y := Row.position M i
    have hy := position_mem (hS hi)
    change y / (1 + l) < v ∧ v ≤ (y + l) / (1 + l) at hv
    have hyl : y ≤ v + l := by
      have hv0 : 0 ≤ v := (div_nonneg hy.1 hp.le).trans hv.1.le
      have hv1 : v ≤ 1 := (spread_subset hl hy hv).2
      nlinarith only [(div_lt_iff₀ hp).mp hv.1, mul_le_mul_of_nonneg_right hv1 hl.le]
    have hyr : v - l ≤ y := by
      have hv0 : 0 ≤ v := (div_nonneg hy.1 hp.le).trans hv.1.le
      nlinarith only [(le_div_iff₀ hp).mp hv.2, mul_nonneg hv0 hl.le]
    change |G v - G y| ≤ G (v + l) - G (v - l)
    exact abs_le.mpr ⟨by linarith only [hG hyl, hG (show v - l ≤ v by linarith)],
      by linarith only [hG hyr, hG (show v ≤ v + l by linarith)]⟩
  have hb := bias_le_osc hS hl (bounded_mem hG.measurable hV) oMem (fun _ hi _ hv => localBound hi hv)
  have area : (∫ v, O v ∂unitVolume) ≤ 2 * l * V := oscillation_integral hG hV hl
  have oSq : (∫ v, O v ^ 2 ∂unitVolume) ≤ 2 * l * V ^ 2 := by
    have pt (v : ℝ) : O v ^ 2 ≤ V * O v := by nlinarith only [mul_le_mul_of_nonneg_right (hO v).2 (hO v).1]
    have hi : Integrable (fun v => O v ^ 2) unitVolume := by simpa only [sq] using product_integrable oMem oMem
    have h := integral_mono hi ((oMem.integrable le_top).const_mul V) pt
    rw [integral_const_mul] at h
    linarith only [h, mul_le_mul_of_nonneg_left area hV0]
  have cf : MemLp (fun v => f v - κ) ⊤ unitVolume := (density_mem M S l).sub (memLp_const _)
  have cs := product_cauchy cf oMem
  have rt : Real.sqrt ((∫ v, (f v - κ) ^ 2 ∂unitVolume) * ∫ v, O v ^ 2 ∂unitVolume) ≤
      3 / 100000 * τ * V := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have prod := mul_le_mul hE oSq (integral_nonneg fun v => sq_nonneg (O v)) (by positivity)
    change (∫ v, (f v - κ) ^ 2 ∂unitVolume) * _ ≤ _ at prod
    apply prod.trans
    dsimp [l]
    nlinarith only [sq_nonneg (τ * V)]
  have split (v : ℝ) : f v * O v = (f v - κ) * O v + κ * O v := by ring
  have he : (∫ v, f v * O v ∂unitVolume) =
      (∫ v, (f v - κ) * O v ∂unitVolume) + κ * (∫ v, O v ∂unitVolume) := by
    simp only [split, integral_add (product_integrable cf oMem) ((oMem.integrable le_top).const_mul κ),
      integral_const_mul]
  apply hb.trans
  change (∫ v, f v * O v ∂unitVolume) ≤ _
  rw [he]
  have hA : 0 ≤ ∫ v, O v ∂unitVolume := integral_nonneg fun v => (hO v).1
  have upper := (le_abs_self _).trans (cs.trans rt)
  have hκA : κ * (∫ v, O v ∂unitVolume) ≤ ∫ v, O v ∂unitVolume := mul_le_of_le_one_left hA hκ
  dsimp [l] at area
  linarith only [upper, hκA, area]

theorem bias_antitone {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) {τ : ℝ} (hτ : 0 < τ)
    (hκ : S.card / Real.sqrt M ≤ 1) {G : ℝ → ℝ} {V : ℝ} (hG : Antitone G)
    (hV : ∀ y, 0 ≤ G y ∧ G y ≤ V)
    (hE : (∫ v, (density M S (τ / 10 ^ 10) v - S.card / Real.sqrt M) ^ 2 ∂unitVolume) ≤ (2001 / 1000) * τ) :
    |bias M S (τ / 10 ^ 10) G| ≤ V * (2 * (1 / 100000 : ℝ) ^ 2 + 3 / 100000) * τ := by
  let l := τ / 10 ^ 10
  have hc : bias M S l (fun _ => V) = 0 := by
    simp only [bias, atom, integral_mul_const, density_mass hS (show 0 < l by dsimp [l]; positivity),
      sum_const, nsmul_eq_mul]
    ring
  have h := bias_monotone hS hτ hκ (G := fun y => V - G y) (V := V)
    (fun _ _ h => sub_le_sub_left (hG h) _)
    (fun y => ⟨sub_nonneg.mpr (hV y).2, sub_le_self _ (hV y).1⟩) hE
  rw [bias_sub _ _ _ (memLp_const _) (bounded_mem hG.measurable hV), hc, zero_sub, abs_neg] at h
  exact h

end

end ErdosSwarm.Erdos530Gap.WindowAnalysis
