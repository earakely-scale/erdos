import ErdosSwarm.Erdos530Gap.WindowPieces

/-!
# Rescaling the five-window integrals

After rescaling by the width, the displacement kernel splits into its two one-sided
profiles. Its single diagonal value drops out of every interval integral. The two
boundary ramps have disjoint interiors of support when the rescaled host has length
at least 100.
-/

namespace ErdosSwarm.Erdos530Gap.WindowQuadrature

open MeasureTheory Set

private lemma abs_div_index (w : ℝ) (j : ℕ) : |w / (j + 1)| ≤ |w| := by
  have h : (0 : ℝ) < j + 1 := by positivity
  rw [abs_div, abs_of_pos h, div_le_iff₀ h]
  nlinarith only [mul_nonneg (abs_nonneg w) (Nat.cast_nonneg (α := ℝ) j)]

private theorem envelope_lipschitz : LipschitzWith 1 Row.envelope := by
  have hlow (w v : ℝ) : Row.envelope w - |w - v| ≤ Row.envelope v := by
    apply le_ciInf
    intro j
    have hb : BddBelow (Set.range (fun k : ℕ => (k : ℝ) + w / (k + 1))) := by
      refine ⟨-|w|, ?_⟩
      rintro _ ⟨k, rfl⟩
      linarith only [(abs_le.mp (abs_div_index w k)).1, Nat.cast_nonneg (α := ℝ) k]
    have h := ciInf_le hb j
    change Row.envelope w ≤ (j : ℝ) + w / (j + 1) at h
    have hd := (le_abs_self _).trans (abs_div_index (w - v) j)
    rw [sub_div] at hd
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro w v
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  constructor
  · linarith only [hlow v w, abs_sub_comm v w]
  · linarith only [hlow w v]

@[fun_prop] theorem continuous_forward : Continuous Row.forward := by
  apply envelope_lipschitz.continuous.comp
  unfold Row.weight Row.windows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  fun_prop

@[fun_prop] theorem continuous_backward : Continuous Row.backward := by
  apply envelope_lipschitz.continuous.comp
  change Continuous (fun x => Row.beta * Row.weight x)
  unfold Row.weight Row.windows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  fun_prop

@[fun_prop] theorem continuous_ramp : Continuous Row.ramp := by
  unfold Row.ramp Row.windows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  fun_prop

private lemma envelope_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ Row.envelope w :=
  le_ciInf fun j => by positivity

theorem forward_nonneg (x : ℝ) : 0 ≤ Row.forward x := envelope_nonneg (weight_nonneg _)

theorem backward_nonneg (x : ℝ) : 0 ≤ Row.backward x :=
  envelope_nonneg (mul_nonneg (by norm_num [Row.beta]) (weight_nonneg _))

theorem ramp_nonneg (x : ℝ) : 0 ≤ Row.ramp x := by
  unfold Row.ramp Row.windows Row.beta
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  positivity

theorem ramp_antitone : Antitone Row.ramp := by
  intro x y h
  unfold Row.ramp Row.windows Row.beta
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  gcongr

private theorem weight_zero {x : ℝ} (hx : 50 ≤ x) : Row.weight x = 0 := by
  have h (l : ℝ) (hl : 0 < l) (hl' : l ≤ 50) : max (1 - x / l) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr ((one_le_div hl).mpr (hl'.trans hx)))
  simp (disch := norm_num) [Row.weight, Row.windows, h]

private theorem envelope_zero : Row.envelope 0 = 0 := by
  apply le_antisymm _ (envelope_nonneg le_rfl)
  have h := ciInf_le (f := fun j : ℕ => (j : ℝ) + 0 / (j + 1))
    (show BddBelow (Set.range _) from ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩) 0
  simpa [Row.envelope] using h

theorem forward_zero {x : ℝ} (hx : 50 ≤ x) : Row.forward x = 0 := by
  simp [Row.forward, weight_zero hx, envelope_zero]

theorem backward_zero {x : ℝ} (hx : 50 ≤ x) : Row.backward x = 0 := by
  simp [Row.backward, weight_zero hx, envelope_zero]

theorem ramp_zero {x : ℝ} (hx : 50 ≤ x) : Row.ramp x = 0 := by
  have h (l : ℝ) (hl : l ≤ 50) : max (l - x) 0 = 0 := max_eq_right (by linarith)
  simp (disch := norm_num) [Row.ramp, Row.windows, h]

noncomputable def kernel (t u : ℝ) : ℝ :=
  if u ≤ t then Row.backward (t - u) else Row.forward (u - t)

noncomputable def boundary (n u : ℝ) : ℝ := Row.ramp u + Row.ramp (n - u)

@[fun_prop] theorem continuous_boundary (n : ℝ) : Continuous (boundary n) := by
  unfold boundary; fun_prop

theorem kernel_nonneg (t u : ℝ) : 0 ≤ kernel t u := by
  unfold kernel; split <;> first | apply backward_nonneg | apply forward_nonneg

theorem boundary_nonneg (n u : ℝ) : 0 ≤ boundary n u := add_nonneg (ramp_nonneg _) (ramp_nonneg _)

/-- Rescale the ambient coordinate. The exceptional diagonal is a singleton of measure zero. -/
theorem rescale (F : ℝ → ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    (∫ y in (0 : ℝ)..1, F (y / τ) (Row.localKernel τ z y)) / τ =
      ∫ u in (0 : ℝ)..1 / τ, F u (kernel (z / τ) u) := by
  let f (u : ℝ) := F u (kernel (z / τ) u)
  have h : (∫ y in (0 : ℝ)..1, F (y / τ) (Row.localKernel τ z y)) = ∫ y in (0 : ℝ)..1, f (y / τ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne z] with y hy _
    rcases lt_or_gt_of_ne hy with h | h
    · simp [f, kernel, Row.localKernel, h, not_lt.mpr h.le,
        (div_le_div_iff_of_pos_right hτ).mpr h.le, sub_div]
    · simp [f, kernel, Row.localKernel, h, not_le.mpr h, div_le_div_iff_of_pos_right hτ, sub_div]
  rw [h, intervalIntegral.integral_comp_div f hτ.ne']
  simp [f, smul_eq_mul, hτ.ne']

theorem integrable_kernel (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (t a b : ℝ) : IntervalIntegrable (fun u => F u (kernel t u)) volume a b := by
  have h₁ : Continuous (fun u => F u (Row.backward (t - u))) :=
    hF.comp (continuous_id.prodMk (continuous_backward.comp (continuous_const.sub continuous_id)))
  have h₂ : Continuous (fun u => F u (Row.forward (u - t))) :=
    hF.comp (continuous_id.prodMk (continuous_forward.comp (continuous_id.sub continuous_const)))
  convert Pieces.intervalIntegrable_ite (s := Iic t) measurableSet_Iic
    (h₁.intervalIntegrable a b) (h₂.intervalIntegrable a b) using 1
  ext u
  by_cases h : u ≤ t <;> simp [kernel, Set.piecewise, h]

/-- Separate the two directions and measure distance from the point in each integral. -/
theorem split_kernel (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    {n t : ℝ} (ht : 0 ≤ t) (htn : t ≤ n) :
    (∫ u in (0 : ℝ)..n, F u (kernel t u)) =
    (∫ v in (0 : ℝ)..(n - t), F (t + v) (Row.forward v)) +
    ∫ v in (0 : ℝ)..t, F (t - v) (Row.backward v) := by
  let left (u : ℝ) := F u (Row.backward (t - u))
  let right (u : ℝ) := F u (Row.forward (u - t))
  have hleft : (∫ u in (0 : ℝ)..t, F u (kernel t u)) = ∫ u in (0 : ℝ)..t, left u := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro x hx; simp [left, kernel, hx.2.le]
  have hright : (∫ u in t..n, F u (kernel t u)) = ∫ u in t..n, right u := by
    apply intervalIntegral.integral_congr_Ioo_of_le htn
    intro x hx; simp [right, kernel, not_le.mpr hx.1]
  have h₁ := intervalIntegral.integral_comp_sub_left (a := 0) (b := t) left t
  have h₂ := intervalIntegral.integral_comp_add_left (a := 0) (b := n - t) right t
  simp [left] at h₁
  simp [right] at h₂
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrable_kernel F hF t 0 t)
    (integrable_kernel F hF t t n), hleft, hright, add_comm]
  exact congrArg₂ (· + ·) h₂.symm h₁.symm

theorem truncate_integral {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, 50 ≤ x → f x = 0)
    (t : ℝ) : (∫ x in (0 : ℝ)..t, f x) = ∫ x in (0 : ℝ)..min t 50, f x := by
  rcases le_or_gt t 50 with ht | ht
  · rw [min_eq_left ht]
  have hz : (∫ x in (50 : ℝ)..t, f x) = ∫ _ in (50 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr_Ioo_of_le ht.le fun x hx => h x hx.1.le
  rw [min_eq_right ht.le, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 50) (hf.intervalIntegrable 50 t), hz]
  simp

theorem boundary_square {n : ℝ} (hn : 100 ≤ n) :
    (∫ u in (0 : ℝ)..n, boundary n u ^ 2) = 2 * ∫ u in (0 : ℝ)..50, Row.ramp u ^ 2 := by
  have h (u : ℝ) : boundary n u ^ 2 = Row.ramp u ^ 2 + Row.ramp (n - u) ^ 2 := by
    rcases le_or_gt u 50 with hu | hu
    · simp [boundary, ramp_zero (x := n - u) (by linarith)]
    · simp [boundary, ramp_zero hu.le]
  simp_rw [h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_comp_sub_left (fun u => Row.ramp u ^ 2) n]
  simp only [sub_self, sub_zero]
  rw [truncate_integral (f := fun u => Row.ramp u ^ 2) (by fun_prop)
    (fun x hx => by simp [ramp_zero hx]) n, min_eq_right (by linarith : 50 ≤ n)]
  ring

end ErdosSwarm.Erdos530Gap.WindowQuadrature
