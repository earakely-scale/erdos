import ErdosSwarm.Erdos530Gap.WindowEnergy
import ErdosSwarm.Erdos530Gap428.Data
import Batteries.Tactic.OpenPrivate

/-!
# The seed energy and the missing differences for the 1/135 row

Equation (3) of `experiments/erdos530/upper-smaller-k/NOTES.md` adds the seed's
ordered pairs to twice the missing positive differences. At mesh width `d` the
corresponding window on the unit interval has width `d / (28 * 135)`. Its box
overlaps give the tent at each pair of seed positions, including the diagonal.
The one-width estimate `WindowAnalysis.energy_add_missing_le` is the real-width
version of Phal and Gemini's sliding-window count (Lemma 3.2).
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.WindowAnalysis

noncomputable section

private def meshTent (d : ℕ) (v : ℝ) : ℝ := max (1 - 28 * |v| / d) 0

/-- The numerator of the energy estimate, evaluated on a single kernel. -/
private def budget (M : ℕ) (S : Finset ℕ) (f : ℝ → ℝ) : ℝ :=
  2 * (∑ k ∈ (host M).filter (fun k => differenceStarts S k = ∅), f (135 * (k : ℝ) / M)) +
    ∑ x ∈ S, ∑ y ∈ S, f (pos M x - pos M y)

open private integral_box_mul from ErdosSwarm.Erdos530Gap.WindowEnergy in
private lemma box_overlap (h a b : ℝ) :
    (∫ t, box h a t * box h b t) = max (h - |a - b|) 0 := by
  rcases le_total a b with hab | hba
  · rw [integral_box_mul hab, abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  · simp_rw [mul_comm (box h a _), integral_box_mul hba, abs_of_nonneg (sub_nonneg.mpr hba)]

open private count_sq integrable_box_mul from ErdosSwarm.Erdos530Gap.WindowEnergy in
private lemma budget_tent {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) {d : ℕ} (hd : 0 < d) :
    budget M S (meshTent d) ≤ S.card + M * ((d : ℝ) / (28 * 135)) := by
  let h : ℝ := (d : ℝ) / (28 * 135)
  have hh : 0 < h := by dsimp [h]; positivity
  have hp (x y : ℕ) :
      (∫ t, box h (Row.position M x) t * box h (Row.position M y) t) =
        h * meshTent d (pos M x - pos M y) := by
    rw [box_overlap, meshTent, mul_max_of_nonneg _ _ hh.le, mul_zero,
      pos, pos, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 135)]
    congr 1
    dsimp [h]
    field_simp
  have hmissing (k : ℕ) : tent (M * h) k = meshTent d (135 * (k : ℝ) / M) := by
    rw [tent, meshTent, abs_of_nonneg (by positivity)]
    congr 2
    dsimp [h]
    field_simp
  have henergy : (∫ t, WindowAnalysis.count M S h t ^ 2) =
      h * (∑ x ∈ S, ∑ y ∈ S, meshTent d (pos M x - pos M y)) := by
    simp only [count_sq]
    rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_box_mul _ _ _)]
    simp_rw [integral_finsetSum _ (fun _ _ => integrable_box_mul _ _ _), hp, ← mul_sum]
  have cap := energy_add_missing_le hM hS hsid hh
  rw [henergy, missingTent] at cap
  simp_rw [hmissing] at cap
  apply le_of_mul_le_mul_left (a := h) _ hh
  change h * (2 * _ + _) ≤ h * ((S.card : ℝ) + M * h)
  linarith only [cap]

private lemma budget_add_mul (M : ℕ) (S : Finset ℕ) (c : ℝ) (f g : ℝ → ℝ) :
    budget M S (fun v => c * f v + g v) = c * budget M S f + budget M S g := by
  simp only [budget, sum_add_distrib, ← mul_sum]
  ring

private def rowKernel (rows : List (ℕ × ℚ × ℚ)) (v : ℝ) : ℝ :=
  (rows.map fun w => ((w.2.1 + w.2.2 : ℚ) : ℝ) * meshTent w.1 v).sum

private lemma budget_rows {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (rows : List (ℕ × ℚ × ℚ))
    (hrows : ∀ w ∈ rows, 0 < w.1 ∧ 0 ≤ w.2.1 + w.2.2) :
    budget M S (rowKernel rows) ≤ (rows.map fun w =>
      ((w.2.1 + w.2.2 : ℚ) : ℝ) * (S.card + M * ((w.1 : ℝ) / (28 * 135)))).sum := by
  induction rows with
  | nil => simp [rowKernel, budget]
  | cons w rows ih =>
    obtain ⟨hd, hc⟩ := hrows w List.mem_cons_self
    have ht := ih (fun u hu => hrows u (List.mem_cons_of_mem _ hu))
    simp only [List.map_cons, List.sum_cons]
    change budget M S (fun v => _ * meshTent w.1 v + rowKernel rows v) ≤ _
    rw [budget_add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (budget_tent hM hS hsid hd)
      (by exact_mod_cast hc)) ht

/-- The area and the diagonal height of the eight tents, in mesh coordinates. -/
theorem window_row_constants : area = 106811 / 100 ∧ centerWeight = 849691 / 100 := by
  norm_num [area, centerWeight, W, weight, windows]

private lemma budget_W {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    budget M S W ≤ S.card * (centerWeight : ℝ) + (M : ℝ) / 135 * area := by
  have heq : (W : ℝ → ℝ) = rowKernel windows := by
    funext v
    norm_num [W, weight, rowKernel, meshTent, windows]
    ring
  rw [heq]
  have hw : ∀ w ∈ windows, 0 < w.1 ∧ 0 ≤ w.2.1 + w.2.2 := by
    intro w hw
    simp only [windows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  refine (budget_rows hM hS hsid windows hw).trans_eq ?_
  norm_num [windows, window_row_constants.1, window_row_constants.2]
  ring

/-- Equation (3) at the eight certified widths. The seed-size ceiling costs at
most one point, so the size hypothesis bounds its normalized diagonal by
`centerWeight / 10 ^ 14`. -/
theorem missing_energy_le {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    2 * missing M S / (scale M) ^ 2 + seedEnergy S (pos M) (scale M) ≤
      135 * (area : ℝ) + (centerWeight : ℝ) / 10 ^ 14 := by
  let m := Real.sqrt M
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num [sigma]) hm
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm₀
  have hb : 0 < scale M := mul_pos (by norm_num [sigma]) hm₀
  have hcard : (S.card : ℝ) ≤ m := by
    have hc : (S.card : ℝ) < (1 - sigma) * m + 1 :=
      hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by norm_num [sigma]) hm₀.le)
    change 10 ^ 14 / sigma ^ 2 ≤ m at hm
    norm_num [sigma] at hc hm
    linarith only [hc, hm]
  have hdiag : (S.card : ℝ) ≤ (scale M) ^ 2 / 10 ^ 14 := by
    have hlo := (div_le_iff₀ (by norm_num [sigma] : 0 < sigma ^ 2)).mp hm
    have hd := mul_le_mul_of_nonneg_right hlo hm₀.le
    change (S.card : ℝ) ≤ (sigma * m) ^ 2 / 10 ^ 14
    change _ ≤ (m * sigma ^ 2) * m at hd
    linarith only [hd, hcard]
  have hfactor : (M : ℝ) / 135 = (scale M) ^ 2 * 135 := by
    rw [scale, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    norm_num [sigma]
    ring
  have hc₀ : 0 ≤ (centerWeight : ℝ) := by norm_num [window_row_constants.2]
  rw [seedEnergy, ← add_div, div_le_iff₀ (sq_pos_of_pos hb)]
  change budget M S W ≤ _
  refine (budget_W hM hS hsid).trans ?_
  rw [hfactor]
  linarith only [mul_le_mul_of_nonneg_right hdiag hc₀]

end

end ErdosSwarm.Erdos530Gap428
