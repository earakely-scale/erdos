import ErdosSwarm.Erdos530Gap96.Charge

/-!
# Box witnesses for the two-tent grid inequality

In Lemma A of `experiments/erdos530/grid-certificate-96/NOTES.md` §1, a window
with left endpoint `v` contains the nodes `v, …, v + 71`. Its height is arbitrary.
The left endpoints range from `-71` to `n`, inclusive.

`box_inequality` proves Lemma A by completing a square on each window and each
node. At a fixed centre, `grid_inequality_of_box_cost` turns the integer bound of
`grid-certificate-96/verify.py` into the grid inequality required by
`Erdos530Gap96.two_tent_of_grid`.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset

/-- Residual at a node after applying the window heights and the potential. -/
noncomputable def boxResidual96 (h Z : ℤ → ℝ) (j : ℤ) : ℝ :=
  1 - 1 / 576 * (∑ v ∈ Icc (j - 71) j, h v) - Z j

/-- Cost of the window witness in Lemma A, including the positive part of each residual. -/
noncomputable def boxCost96 (n : ℕ) (h Z : ℤ → ℝ) : ℝ :=
  (∑ v ∈ Icc (-71 : ℤ) n, h v ^ 2) / 576 +
    (∑ j ∈ Icc (0 : ℤ) n, (max 0 (boxResidual96 h Z j)) ^ 2) / 3

private noncomputable def windowMass (n : ℕ) (u : ℤ → ℝ) (v : ℤ) : ℝ :=
  ∑ j ∈ Icc (0 : ℤ) n, if j - 71 ≤ v ∧ v ≤ j then u j else 0

/-- Convert the right endpoints in `box96_gram` to the certificate's left endpoints. -/
private theorem sum_window_sq (n : ℕ) (u : ℤ → ℝ) :
    (∑ j ∈ Icc (0 : ℤ) n, ∑ k ∈ Icc (0 : ℤ) n, u j * u k * box96 72 (j - k)) =
      ∑ v ∈ Icc (-71 : ℤ) n, windowMass n u v ^ 2 := by
  rw [box96_gram]
  symm
  refine sum_of_injOn (fun v : ℤ => v + 71) (fun _ _ _ _ he => add_right_cancel he) ?_ ?_ ?_
  · intro v hv
    have := mem_Icc.mp hv
    apply mem_Icc.mpr
    change 0 ≤ v + 71 ∧ v + 71 ≤ (n : ℤ) + 72
    omega
  · intro r hr hmiss
    have hr' := mem_Icc.mp hr
    have hlast : (n : ℤ) + 72 ≤ r := by
      by_contra h
      exact hmiss ⟨r - 71, mem_Icc.mpr (by omega), sub_add_cancel r 71⟩
    have hzero : (∑ j ∈ Icc (0 : ℤ) n,
        if j ≤ r ∧ r < j + (72 : ℕ) then u j else 0) = 0 := by
      apply sum_eq_zero
      intro j hj
      have := mem_Icc.mp hj
      rw [if_neg (by omega)]
    rw [hzero]
    norm_num
  · intro v _
    unfold windowMass
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [show (j - 71 ≤ v ∧ v ≤ j) ↔ (j ≤ v + 71 ∧ v + 71 < j + (72 : ℕ)) by omega]

private theorem gridForm_windows (n : ℕ) (u : ℤ → ℝ) :
    576 * gridForm n u u =
      (∑ v ∈ Icc (-71 : ℤ) n, windowMass n u v ^ 2) +
        1728 * ∑ j ∈ Icc (0 : ℤ) n, u j ^ 2 := by
  have hdiag (j : ℤ) (hj : j ∈ Icc (0 : ℤ) n) :
      (∑ k ∈ Icc (0 : ℤ) n, u j * u k * (if j - k = 0 then (1728 : ℝ) else 0)) =
        1728 * u j ^ 2 := by
    simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, if_pos hj]
    ring
  rw [← sum_window_sq, mul_sum, ← sum_congr rfl hdiag, ← sum_add_distrib]
  unfold gridForm
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  linear_combination u j * u k * gridW_eq (j - k)

private theorem sum_window_height (n : ℕ) (u h : ℤ → ℝ) :
    (∑ v ∈ Icc (-71 : ℤ) n, h v * windowMass n u v) =
      ∑ j ∈ Icc (0 : ℤ) n, (∑ v ∈ Icc (j - 71) j, h v) * u j := by
  simp_rw [windowMass, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hfilter : (Icc (-71 : ℤ) n).filter (fun v => j - 71 ≤ v ∧ v ≤ j) = Icc (j - 71) j := by
    have := mem_Icc.mp hj
    ext v
    simp only [mem_filter, mem_Icc]
    omega
  rw [sum_mul, ← hfilter, sum_filter]
  exact sum_congr rfl fun v _ => by rw [mul_ite, mul_zero]

private theorem residual_bound {u r : ℝ} (hu : 0 ≤ u) :
    2 * r * u ≤ 3 * u ^ 2 + (max 0 r) ^ 2 / 3 := by
  have h := mul_le_mul_of_nonneg_right (le_max_right 0 r) hu
  nlinarith only [h, sq_nonneg (3 * u - max 0 r)]

/-- Lemma A. Any real heights on the windows and any potential on the nodes
bound the grid form from below for nonnegative masses. -/
theorem box_inequality (n : ℕ) (h Z u : ℤ → ℝ) (hu : ∀ j ∈ Icc (0 : ℤ) n, 0 ≤ u j) :
    2 * ∑ j ∈ Icc (0 : ℤ) n, u j - 1 / 576 * (∑ v ∈ Icc (-71 : ℤ) n, h v ^ 2) -
      1 / 3 * (∑ j ∈ Icc (0 : ℤ) n, (max 0 (boxResidual96 h Z j)) ^ 2) ≤
      gridForm n u u + 2 * ∑ j ∈ Icc (0 : ℤ) n, Z j * u j := by
  have hw : 2 * (∑ v ∈ Icc (-71 : ℤ) n, h v * windowMass n u v) -
      (∑ v ∈ Icc (-71 : ℤ) n, h v ^ 2) ≤ ∑ v ∈ Icc (-71 : ℤ) n, windowMass n u v ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun v _ => by nlinarith only [sq_nonneg (windowMass n u v - h v)]
  have hj : (∑ j ∈ Icc (0 : ℤ) n, (2 * u j - (max 0 (boxResidual96 h Z j)) ^ 2 / 3)) ≤
      ∑ j ∈ Icc (0 : ℤ) n,
        ((∑ v ∈ Icc (j - 71) j, h v) * u j / 288 + 3 * u j ^ 2 + 2 * (Z j * u j)) := by
    refine sum_le_sum fun j hj => ?_
    have ht := residual_bound (r := boxResidual96 h Z j) (hu j hj)
    dsimp only [boxResidual96] at ht ⊢
    linarith only [ht]
  rw [sum_window_height] at hw
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div] at hj
  linarith only [gridForm_windows n u, hw, hj]

/-- The exact integer cost bound in §1 of the grid certificate supplies the hypothesis
of `two_tent_of_grid` at the specified centre. Heights may have either sign. -/
theorem grid_inequality_of_box_cost (n : ℕ) (i : ℤ) (H : ℤ → ℤ) :
    let C : ℤ := 2 ^ 12
    let k (t : ℤ) := max 0 (72 - |t|) + if t = 0 then 1728 else 0
    let R (j : ℤ) := 2304 * C - 4 * (∑ v ∈ Icc (j - 71) j, H v) - 25 * C * k (j - i)
    600 * (27648 * (∑ v ∈ Icc (-71 : ℤ) n, H v ^ 2) +
      ∑ j ∈ Icc (0 : ℤ) n, (max 0 (R j)) ^ 2) ≤ (50 * (n : ℤ) - 1212) * 15925248 * C ^ 2 →
    ∀ u : ℤ → ℝ, (∀ j ∈ Icc (0 : ℤ) n, 0 ≤ u j) →
      2 * ∑ j ∈ Icc (0 : ℤ) n, u j - n / 12 + 2 + 1 / 50 ≤
        gridForm n u u + 25 / 2 * ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j := by
  intro C k R hcost u hu
  let h (v : ℤ) : ℝ := H v / (C : ℝ)
  let Z (j : ℤ) : ℝ := 25 / 4 * gridW (j - i)
  have hk (t : ℤ) : (k t : ℝ) = 576 * gridW t := by
    rw [gridW_eq, box96]
    dsimp only [k]
    split_ifs <;> push_cast <;> norm_num
  have hr (j : ℤ) : boxResidual96 h Z j = (R j : ℝ) / (2304 * C) := by
    have hR : (R j : ℝ) = 2304 * (C : ℝ) - 4 * (∑ v ∈ Icc (j - 71) j, (H v : ℝ)) -
        25 * (C : ℝ) * (k (j - i) : ℝ) := by
      simp only [R, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_ofNat]
    rw [hR, hk, boxResidual96]
    simp only [h, Z, ← sum_div]
    norm_num [C]
    ring
  have hpos (j : ℤ) : max 0 (boxResidual96 h Z j) =
      ((max 0 (R j) : ℤ) : ℝ) / (2304 * C) := by
    rw [hr, Int.cast_max, Int.cast_zero,
      ← max_div_div_right (by norm_num [C] : (0 : ℝ) ≤ 2304 * C), zero_div]
  -- The real cost has common denominator 15925248 C².
  let E : ℤ := 27648 * (∑ v ∈ Icc (-71 : ℤ) n, H v ^ 2) +
    ∑ j ∈ Icc (0 : ℤ) n, (max 0 (R j)) ^ 2
  have hscale : boxCost96 n h Z = (E : ℝ) / (15925248 * (C : ℝ) ^ 2) := by
    simp only [boxCost96, hpos, h, div_pow, ← sum_div, E, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_sum, Int.cast_pow]
    norm_num [C]
    ring
  have hreal : 600 * (E : ℝ) ≤ (50 * (n : ℝ) - 1212) * 15925248 * (C : ℝ) ^ 2 := by
    exact_mod_cast hcost
  have bound : boxCost96 n h Z ≤ n / 12 - 2 - 1 / 50 := by
    rw [hscale, div_le_iff₀ (by norm_num [C])]
    linear_combination (1 / 600 : ℝ) * hreal
  have hz : (∑ j ∈ Icc (0 : ℤ) n, Z j * u j) =
       25 / 4 * ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j := by
    simp only [Z, mul_assoc, mul_sum]
  have hb := box_inequality n h Z u hu
  rw [hz] at hb
  unfold boxCost96 at bound
  linarith only [hb, bound]

end ErdosSwarm.Erdos530Gap96
