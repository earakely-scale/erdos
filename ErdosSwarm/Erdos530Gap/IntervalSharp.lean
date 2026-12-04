import ErdosSwarm.Erdos530Gap.Interval
import Mathlib.Algebra.Order.Chebyshev

/-!
# A sharp interval estimate for sets with few additive quadruples

Equation (9) of `experiments/erdos530/upper-threshold/NOTES.md`, §5, refines the
sliding-window argument of Phal and Gemini (Lemma 3.2). Counting pairs of
three-term progressions with the same midpoint bounds the repeated differences
in the optimized integer window of `ErdosSwarm.Erdos530Gap.Interval`.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset

/-- If `P` counts the progressions and `e` the sorted quadruples, then
`P² ≤ |J|(P + 2e)` by Cauchy–Schwarz over the midpoints. -/
private lemma card_progressions_sq_le (J : Finset ℕ) :
    (J.sigma (progressionStarts J)).card ^ 2 ≤
      J.card * ((J.sigma (progressionStarts J)).card + 2 * (additiveQuadruples J).card) := by
  let p (b : ℕ) := (progressionStarts J b).card
  have hsq (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith only [ih]
  rw [card_sigma]
  calc
    _ ≤ J.card * ∑ b ∈ J, (p b) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = J.card * ((∑ b ∈ J, p b) + 2 * ∑ b ∈ J, (p b).choose 2) := by
      simp_rw [hsq]
      rw [sum_add_distrib, ← mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (sum_choose_two_progressionStarts_le J)) _)

/-- Solve the quadratic inequality from the optimized window, then divide by `m`. -/
private lemma div_le_of_window_bound {j m C : ℝ} (hm : 0 < m) (hj : 0 ≤ j) (hC : 0 ≤ C)
    (h : j ≤ m + Real.sqrt (j * C)) :
    j / m ≤ 1 + C / (2 * m) + Real.sqrt (C / m + C ^ 2 / (4 * m ^ 2)) := by
  let s := Real.sqrt (j * C)
  have hs : s ^ 2 = j * C := Real.sq_sqrt (mul_nonneg hj hC)
  have hmul : j * C ≤ (m + s) * C := mul_le_mul_of_nonneg_right h hC
  have hsq : (s - C / 2) ^ 2 ≤ m * C + (C / 2) ^ 2 := by nlinarith only [hs, hmul]
  have hroot := Real.le_sqrt_of_sq_le hsq
  have hrad : C / m + C ^ 2 / (4 * m ^ 2) = (m * C + (C / 2) ^ 2) / m ^ 2 := by
    field_simp
    ring
  calc
    j / m ≤ (m + C / 2 + Real.sqrt (m * C + (C / 2) ^ 2)) / m :=
      div_le_div_of_nonneg_right (by linarith only [h, hroot]) hm.le
    _ = _ := by
      rw [hrad, Real.sqrt_div' _ (sq_nonneg m), Real.sqrt_sq hm.le,
        add_div, add_div, div_self hm.ne', div_div]

/-- Sharp interval estimate (9) when the number of sorted additive quadruples is
at most `|J| * L`. -/
theorem card_div_sqrt_le_of_additiveQuadruples_le {J : Finset ℕ} {M : ℕ} {L : ℝ}
    (hM : 1 ≤ M) (hJ : J ⊆ Icc 1 M) (hL : 0 ≤ L)
    (he : ((additiveQuadruples J).card : ℝ) ≤ J.card * L) :
    let m := Real.sqrt M
    let C := 2 + Real.sqrt (1 + 8 * L) + 4 * L
    (J.card : ℝ) / m ≤ 1 + C / (2 * m) + Real.sqrt (C / m + C ^ 2 / (4 * m ^ 2)) := by
  let m := Real.sqrt M
  let C := 2 + Real.sqrt (1 + 8 * L) + 4 * L
  let j : ℝ := J.card
  let P := (J.sigma (progressionStarts J)).card
  let e := (additiveQuadruples J).card
  let B := P + 2 * e
  have hm : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hj : 0 ≤ j := Nat.cast_nonneg _
  have he' : (e : ℝ) ≤ j * L := he
  have hP : (P : ℝ) ^ 2 ≤ j * ((P : ℝ) + 2 * e) := by
    dsimp only [P, j, e]
    exact_mod_cast card_progressions_sq_le J
  have hsq : (2 * (P : ℝ) - j) ^ 2 ≤ (j * Real.sqrt (1 + 8 * L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [hP, mul_le_mul_of_nonneg_left he' hj]
  have hlin := le_of_sq_le_sq hsq (mul_nonneg hj (Real.sqrt_nonneg _))
  have hB : j + 2 * (B : ℝ) ≤ j * C := by
    dsimp only [B, C]
    push_cast
    nlinarith only [hlin, he']
  have hwin : j ≤ m + Real.sqrt (j + 2 * (B : ℝ)) :=
    card_le_sqrt_add_sqrt_of_differenceExcess hM hJ (differenceExcess_le_progressions_add J)
  exact div_le_of_window_bound hm hj (show 0 ≤ C by dsimp only [C]; positivity)
    (hwin.trans (add_le_add (le_refl m) (Real.sqrt_le_sqrt hB)))

end ErdosSwarm.Erdos530Gap
