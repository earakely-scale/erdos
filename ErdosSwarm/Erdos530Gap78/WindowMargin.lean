import ErdosSwarm.Erdos530Gap.WindowCertificate
import Batteries.Tactic.OpenPrivate

/-!
# The uniform row with allowance `r = 1/100` (Erdős #530, brief B3d)

`Erdos530Gap.row_margin` certifies `48 + Row.peak / 10000 < Row.lowerScore τ κ z`. The
window transfer (12) of `experiments/erdos530/upper-deletion-constant/NOTES.md` §4 needs
the allowance `r = 1/100`: `48 + Row.peak / 100 < Row.lowerScore τ κ z`. The row, the
quadrature and the variance bound are the accepted ones; only the rational cell test is
rerun, with the larger cost and a finer list of cells near the left edge (ends `j/8` for
`j ≤ 24`, then the integers `4, …, 50`). At `r = 1/100`, the cell `[2, 3]` of the accepted
list fails the test (`old_cell_fails`).

The three private lemmas `moment`, `variance_le` and `integral_prefix` of
`Erdos530Gap/WindowCertificate.lean` are used through `open private`, so the accepted file
is not changed.
-/

namespace ErdosSwarm.Erdos530Gap78.WindowMargin

open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.WindowQuadrature

open private moment variance_le integral_prefix from ErdosSwarm.Erdos530Gap.WindowCertificate

/-- The cost of `WindowQuadrature.cost` with the target `48 + peak / 100`. -/
def cost100 : ℚ := cost + 491 / 25 * (1 / 100 - 1 / 10000)

theorem cost100_eq :
    (18785187 / 20000 + 54166941056067 / 16000000000 : ℝ) / 48 +
      Row.smoothingError + (48 + Row.peak / 100) = (cost100 : ℝ) := by
  have e : (cost100 : ℝ) = cost + 491 / 25 * (1 / 100 - 1 / 10000) := by
    rw [cost100]; push_cast; ring
  rw [e, ← cost_eq, Row.peak]; ring

/-- Check the sign before squaring and a squared margin of at least `1`. -/
def good100 (a b : ℚ) (near : Bool) : Bool :=
  let A := 99 / 100 * qMass a - cost100
  let V := qSquares b - 2 * (99 / 100) / 48 * (if near then qOverlap a b else 0)
  decide (0 < A ∧ 2001 / 1000 * V + 1 ≤ A ^ 2)

def ends100 : List ℚ :=
  (List.range 24).map (fun j => ((j : ℚ) + 1) / 8) ++ (List.range 47).map (fun j => (j : ℚ) + 4)

def chain100 (a : ℚ) : List ℚ → Bool
  | [] => decide (a = 50)
  | b::bs => decide (0 ≤ a ∧ a ≤ b ∧ b ≤ 50) && good100 a b true && chain100 b bs

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem all_cells100 : chain100 0 ends100 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem last_cell100 : good100 50 50 false = true := by decide +kernel

/-- At allowance `1/100`, the cell `[3/2, 2]` of the accepted list passes the test and
the next cell `[2, 3]` fails. -/
theorem old_cell_fails : good100 (3 / 2) 2 true = true ∧ good100 2 3 true = false := by
  decide +kernel

lemma chain100_covers {t : ℝ} (ht : t < 50) (a : ℚ) (bs : List ℚ)
    (h : chain100 a bs = true) (ha : (a : ℝ) ≤ t) :
    ∃ i j : ℚ, 0 ≤ i ∧ i ≤ j ∧ j ≤ 50 ∧ i ≤ t ∧ t ≤ j ∧ good100 i j true = true := by
  induction bs generalizing a with
  | nil =>
    simp [chain100] at h
    subst a
    norm_num at ha
    linarith
  | cons b bs ih =>
    simp only [chain100, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨ha₀, hab, hb⟩, hgood⟩, htail⟩
    rcases le_or_gt t b with h | h
    · exact ⟨a, b, ha₀, hab, hb, ha, h, hgood⟩
    · exact ih _ htail h.le

theorem exists_cell100 {t : ℝ} (ht : 0 ≤ t) :
    ∃ (a b : ℚ) (near : Bool), 0 ≤ a ∧ b ≤ 50 ∧ (a : ℝ) ≤ min t 50 ∧
      min t 50 ≤ b ∧ (near = true → t ≤ b) ∧ good100 a b near = true := by
  rcases lt_or_ge t 50 with ht' | ht'
  · obtain ⟨a, b, ha, _, hb, hat, htb, h⟩ :=
      chain100_covers ht' 0 ends100 all_cells100 (by simpa using ht)
    exact ⟨a, b, true, ha, hb, by simpa [min_eq_left ht'.le] using hat,
      by simpa [min_eq_left ht'.le] using htb, fun _ => htb, h⟩
  · exact ⟨50, 50, false, by norm_num, le_rfl, by simp [min_eq_right ht'],
      by simp [min_eq_right ht'], by simp, last_cell100⟩

theorem cell_inequalities100 {a b : ℚ} {near : Bool} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : good100 a b near = true) :
    let A := 99 / 100 * mass a - (cost100 : ℝ)
    let V := squares b - 2 * (99 / 100) / 48 * (if near then overlap a b else 0)
    0 < A ∧ 2001 / 1000 * V + 1 ≤ A ^ 2 := by
  simp only [good100, decide_eq_true_eq] at h
  cases near <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals
    rw [← qMass_cast ha, ← qSquares_cast hb]
    try rw [← qOverlap_cast ha]
    exact ⟨by simpa using (Rat.cast_lt (K := ℝ)).mpr h.1,
      by simpa using (Rat.cast_le (K := ℝ)).mpr h.2⟩

/-- The five-window lower score exceeds the threshold with allowance `r = 1/100` at every
position on the left half, uniformly for all deficits up to one percent. -/
theorem row_margin_100 {τ κ z : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100)
    (hκ : 1 - τ ≤ κ) (hκ' : κ ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    48 + Row.peak / 100 < Row.lowerScore τ κ z := by
  have hκ₀ : (99 : ℝ) / 100 ≤ κ := by linarith
  have ht : 0 ≤ z / τ := div_nonneg hz hτ.le
  have hn : (100 : ℝ) ≤ 1 / τ := (le_div_iff₀ hτ).mpr (by linarith)
  have hspan : (50 : ℝ) ≤ 1 / τ - z / τ := by
    rw [← sub_div, le_div_iff₀ hτ]; linarith
  obtain ⟨a, b, near, ha, _, hat, htb, hnear, hgood⟩ := exists_cell100 ht
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast (ha'.trans (hat.trans htb))
  obtain ⟨hA, hV⟩ := cell_inequalities100 ha hb' hgood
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
  have hs : Real.sqrt (2001 / 1000 * Row.varianceBound τ κ z) <
      99 / 100 * mass a - (cost100 : ℝ) :=
    (Real.sqrt_lt' hA).mpr ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans_lt
      (lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 1)) hV))
  unfold Row.lowerScore
  linarith only [hmass, hs, cost100_eq]

end ErdosSwarm.Erdos530Gap78.WindowMargin
