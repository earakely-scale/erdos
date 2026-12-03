import ErdosSwarm.Erdos530Gap.WindowCells
import ErdosSwarm.Erdos530Gap.WindowIntegrals

/-!
# The five-window row has a positive margin

This proves the rational certificate in the appendix of
`experiments/erdos530/paper/gap.tex`. The one-sided profiles and the endpoint ramps
give bounds on the first and second moments that hold throughout each position cell.
The cross term with the left ramp is retained up to distance 50. This is the numerical
step of the covering argument that refines Phal and Gemini's Lemma 4.4.
-/

namespace ErdosSwarm.Erdos530Gap

open MeasureTheory Set WindowQuadrature

private lemma integral_prefix {f : ℝ → ℝ} (hf : Continuous f) (h₀ : ∀ x, 0 ≤ f x)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in (0 : ℝ)..a, f x) ≤ ∫ x in (0 : ℝ)..b, f x :=
  intervalIntegral.integral_mono_interval le_rfl ha hab (Filter.Eventually.of_forall h₀)
    (hf.intervalIntegrable _ _)

private lemma integral_prefix_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hg₀ : ∀ x, 0 ≤ g x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (h : ∀ x, f x ≤ g x) :
    (∫ x in (0 : ℝ)..a, f x) ≤ ∫ x in (0 : ℝ)..b, g x :=
  (intervalIntegral.integral_mono ha (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h).trans
    (integral_prefix hg hg₀ ha hab)

private lemma moment {n t : ℝ} (ht : 0 ≤ t) (hn : 50 ≤ n - t)
    (g : ℝ → ℝ) (hg : Continuous g) (hz : g 0 = 0) :
    (∫ u in (0 : ℝ)..n, g (kernel t u)) =
      (∫ v in (0 : ℝ)..50, g (Row.forward v)) +
      ∫ v in (0 : ℝ)..min t 50, g (Row.backward v) := by
  rw [split_kernel (fun _ w => g w) (hg.comp continuous_snd) ht (by linarith)]
  rw [truncate_integral (f := fun x => g (Row.forward x)) (hg.comp continuous_forward) (fun x hx => by simp [forward_zero hx, hz]),
    min_eq_right hn, truncate_integral (f := fun x => g (Row.backward x)) (hg.comp continuous_backward)
      (fun x hx => by simp [backward_zero hx, hz]) t]

private lemma cross_nonneg {n : ℝ} (hn : 0 ≤ n) (t : ℝ) :
    0 ≤ ∫ u in (0 : ℝ)..n, kernel t u * boundary n u :=
  intervalIntegral.integral_nonneg_of_forall hn fun u =>
    mul_nonneg (kernel_nonneg t u) (boundary_nonneg n u)

/-- Move each displacement to the rightmost allowed position of the cell in the left
ramp. The monotone ramp there gives a lower bound for both signs of displacement. -/
private lemma cross_bound {n t a b : ℝ} (ht : 0 ≤ t) (hn : 50 ≤ n - t)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) :
    overlap a b ≤ ∫ u in (0 : ℝ)..n, kernel t u * boundary n u := by
  rw [split_kernel (fun u w => w * boundary n u) (by unfold Function.uncurry; fun_prop)
    ht (by linarith)]
  apply add_le_add
  · refine integral_prefix_mono (by fun_prop) (by fun_prop) ?_ (by norm_num) hn ?_
    · exact fun x => mul_nonneg (forward_nonneg x) (boundary_nonneg _ _)
    · intro v
      exact mul_le_mul_of_nonneg_left ((ramp_antitone (add_le_add htb (le_rfl (a := v)))).trans
        (le_add_of_nonneg_right (ramp_nonneg _))) (forward_nonneg v)
  · refine integral_prefix_mono (by fun_prop) (by fun_prop) ?_ ha hat ?_
    · exact fun x => mul_nonneg (backward_nonneg x) (boundary_nonneg _ _)
    · intro v
      exact mul_le_mul_of_nonneg_left ((ramp_antitone (sub_le_sub_right htb v)).trans
        (le_add_of_nonneg_right (ramp_nonneg _))) (backward_nonneg v)

private lemma variance_eq {τ κ z : ℝ} (hτ : 0 < τ) :
    let t := z / τ
    let n := 1 / τ
    Row.varianceBound τ κ z =
      (∫ u in (0 : ℝ)..n, kernel t u ^ 2) +
      (κ / 48) ^ 2 * (∫ u in (0 : ℝ)..n, boundary n u ^ 2) -
      (2 * κ / 48) * ∫ u in (0 : ℝ)..n, kernel t u * boundary n u := by
  dsimp only
  let t := z / τ
  let n := 1 / τ
  have hn : Row.varianceBound τ κ z = ∫ u in (0 : ℝ)..n, (kernel t u - κ * boundary n u / 48) ^ 2 := by
    simpa only [Row.varianceBound, n, t, boundary, sub_div] using
      rescale (fun u w => (w - κ * boundary n u / 48) ^ 2) hτ z
  have hp (u : ℝ) : (kernel t u - κ * boundary n u / 48) ^ 2 =
      kernel t u ^ 2 + (κ / 48) ^ 2 * boundary n u ^ 2 - (2 * κ / 48) * (kernel t u * boundary n u) := by ring
  have hk := integrable_kernel (fun _ w => w ^ 2) (by unfold Function.uncurry; fun_prop) t 0 n
  have hc := integrable_kernel (fun u w => w * boundary n u)
    (by unfold Function.uncurry; fun_prop) t 0 n
  have hb : IntervalIntegrable (fun u => boundary n u ^ 2) volume 0 n :=
    ((continuous_boundary n).pow 2).intervalIntegrable 0 n
  rw [hn]
  simp_rw [hp]
  rw [intervalIntegral.integral_sub (hk.add (hb.const_mul _)) (hc.const_mul _),
    intervalIntegral.integral_add hk (hb.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma variance_le {τ κ z a b : ℝ} {near : Bool} (hτ : 0 < τ)
    (hκ : 99 / 100 ≤ κ) (hκ' : κ ≤ 1) (hn : 100 ≤ 1 / τ) (ht : 0 ≤ z / τ)
    (hspan : 50 ≤ 1 / τ - z / τ) (ha : 0 ≤ a) (hat : a ≤ min (z / τ) 50)
    (htb : min (z / τ) 50 ≤ b) (hnear : near = true → z / τ ≤ b) :
    Row.varianceBound τ κ z ≤ squares b - 2 * (99 / 100) / 48 * (if near then overlap a b else 0) := by
  let t := z / τ
  let n := 1 / τ
  have h₁ := moment ht hspan (fun x => x ^ 2) (by fun_prop) (by norm_num)
  have h₂ := integral_prefix (continuous_backward.pow 2) (fun _ => sq_nonneg _)
    (le_min ht (by norm_num)) htb
  have hleft : (∫ u in (0 : ℝ)..n, kernel t u ^ 2) ≤
      (∫ v in (0 : ℝ)..50, Row.forward v ^ 2) + ∫ v in (0 : ℝ)..b, Row.backward v ^ 2 := by
    rw [h₁]; exact add_le_add le_rfl h₂
  have hP : 0 ≤ ∫ u in (0 : ℝ)..50, Row.ramp u ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ => sq_nonneg _
  have hright : (κ / 48) ^ 2 * (∫ u in (0 : ℝ)..n, boundary n u ^ 2) ≤
      2 / 48 ^ 2 * ∫ u in (0 : ℝ)..50, Row.ramp u ^ 2 := by
    rw [boundary_square hn, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hP
    have h₀ : 0 ≤ κ := by linarith
    nlinarith only [sq_le_sq' (by linarith : -1 ≤ κ) hκ']
  have hJ : (if near then overlap a b else 0) ≤ ∫ u in (0 : ℝ)..n, kernel t u * boundary n u := by
    cases near
    · exact cross_nonneg (by dsimp [n]; positivity) t
    · exact cross_bound ht hspan ha (hat.trans (min_le_left _ _)) (hnear rfl)
  have hcross : 2 * (99 / 100) / 48 * (if near then overlap a b else 0) ≤
      (2 * κ / 48) * ∫ u in (0 : ℝ)..n, kernel t u * boundary n u :=
    (mul_le_mul_of_nonneg_left hJ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (cross_nonneg (by dsimp [n]; positivity) t))
  rw [variance_eq hτ]
  exact sub_le_sub (add_le_add hleft hright) hcross

/-- The five-window lower score exceeds the covering threshold at every position
on the left half, uniformly for all deficits up to one percent. -/
theorem row_margin {τ κ z : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100)
    (hκ : 1 - τ ≤ κ) (hκ' : κ ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    48 + Row.peak / 10000 < Row.lowerScore τ κ z := by
  have hκ₀ : (99 : ℝ) / 100 ≤ κ := by linarith
  have ht : 0 ≤ z / τ := div_nonneg hz hτ.le
  have hn : (100 : ℝ) ≤ 1 / τ := (le_div_iff₀ hτ).mpr (by linarith)
  have hspan : (50 : ℝ) ≤ 1 / τ - z / τ := by
    rw [← sub_div, le_div_iff₀ hτ]; linarith
  obtain ⟨a, b, near, ha, _, hat, htb, hnear, hgood⟩ := exists_cell ht
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast (ha'.trans (hat.trans htb))
  obtain ⟨hA, hV⟩ := cell_inequalities ha hb' hgood
  have hbound := variance_le hτ hκ₀ hκ' hn ht hspan ha' hat htb hnear
  have hm := moment ht hspan id continuous_id rfl
  have hI : mass a ≤ Row.integralKernel τ z := by
    rw [Row.integralKernel, rescale (fun _ w => w) hτ z]
    simp only [id_eq] at hm
    rw [hm, mass]
    exact add_le_add le_rfl (integral_prefix continuous_backward backward_nonneg ha' hat)
  have hI₀ : 0 ≤ mass a := add_nonneg
    (intervalIntegral.integral_nonneg_of_forall (by norm_num) forward_nonneg)
    (intervalIntegral.integral_nonneg_of_forall ha' backward_nonneg)
  have hmass : 99 / 100 * mass a ≤ κ * Row.integralKernel τ z :=
    mul_le_mul hκ₀ hI hI₀ (by linarith)
  have hs : Real.sqrt (2001 / 1000 * Row.varianceBound τ κ z) < 99 / 100 * mass a - (cost : ℝ) :=
    (Real.sqrt_lt' hA).mpr ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_lt
      (lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1165 / 1000)) hV))
  unfold Row.lowerScore
  linarith only [hmass, hs, cost_eq]

end ErdosSwarm.Erdos530Gap
