import ErdosSwarm.Erdos530Gap.WindowPieces

/-!
# Rational inequalities for all positions of the five-window row

The finite cells have endpoints 0 through 50, with five extra cuts near the left edge.
Beyond 50 both displacement profiles are fully available. There we discard the cross term.
-/

namespace ErdosSwarm.Erdos530Gap.WindowQuadrature

open Pieces

private def one : Pieces Quad := .leaf ⟨1, 0, 0⟩

noncomputable def mass (a : ℝ) : ℝ := (∫ v in (0 : ℝ)..50, Row.forward v) + ∫ v in (0 : ℝ)..a, Row.backward v

noncomputable def squares (b : ℝ) : ℝ := (∫ v in (0 : ℝ)..50, Row.forward v ^ 2) +
  (∫ v in (0 : ℝ)..b, Row.backward v ^ 2) + 2 / 48 ^ 2 * ∫ v in (0 : ℝ)..50, Row.ramp v ^ 2

noncomputable def overlap (a b : ℝ) : ℝ := (∫ v in (0 : ℝ)..50, Row.forward v * Row.ramp (b + v)) +
  ∫ v in (0 : ℝ)..a, Row.backward v * Row.ramp (b - v)

def qMass (a : ℚ) : ℚ := productArea plus one 0 50 + productArea minus one 0 a

def qSquares (b : ℚ) : ℚ := productArea plus plus 0 50 + productArea minus minus 0 b +
    2 / 48 ^ 2 * productArea (rampAt 0 false) (rampAt 0 false) 0 50

def qOverlap (a b : ℚ) : ℚ := productArea plus (rampAt b false) 0 50 +
    productArea minus (rampAt b true) 0 a

/-- The constant subtracted from the mass, including the target and the smoothing
error. The value of the ramp at the origin is the sum of the five window terms. -/
def cost : ℚ :=
  let peak := 491 / 25
  let rampOrigin := 3494806767 / 8000000
  let variation := 4 * peak + 2 * rampOrigin / 48
  let smoothing := variation * (2 * (1 / 100000) ^ 2 + 3 / 100000) +
    (70623 / 625) / (96 * 10 ^ (14 : ℕ))
  (18785187 / 20000 + 54166941056067 / 16000000000) / 48 + smoothing + (48 + peak / 10000)

theorem cost_eq :
    (18785187 / 20000 + 54166941056067 / 16000000000 : ℝ) / 48 +
      Row.smoothingError + (48 + Row.peak / 10000) = (cost : ℝ) := by
  norm_num [cost, Row.smoothingError, Row.peak, Row.ramp, Row.windows, Row.beta]

/-- Check the sign before squaring and the paper's uniform squared margin. -/
def good (a b : ℚ) (near : Bool) : Bool :=
  let A := 99 / 100 * qMass a - cost
  let V := qSquares b - 2 * (99 / 100) / 48 * (if near then qOverlap a b else 0)
  decide (0 < A ∧ 2001 / 1000 * V + 1165 / 1000 ≤ A ^ 2)

private def ends : List ℚ :=
  [1 / 8, 1 / 4, 1 / 2, 3 / 4, 1, 3 / 2, 2] ++ (List.range 48).map (fun j => (j : ℚ) + 3)

private def chain (a : ℚ) : List ℚ → Bool
  | [] => decide (a = 50)
  | b::bs => decide (0 ≤ a ∧ a ≤ b ∧ b ≤ 50) && good a b true && chain b bs

private theorem area_eq (p r : Pieces Quad) (f g : ℝ → ℝ) {b : ℚ} (hb : 0 ≤ b)
    (hp : ∀ x, 0 ≤ x → p.val x = f x) (hr : ∀ x, 0 ≤ x → r.val x = g x) :
    (productArea p r 0 b : ℝ) = ∫ x in (0 : ℝ)..b, f x * g x := by
  rw [← integral_product _ _ _ _ hb, Rat.cast_zero]
  apply intervalIntegral.integral_congr_Ioo_of_le (by exact_mod_cast hb)
  intro x hx
  exact congrArg₂ (· * ·) (hp _ hx.1.le) (hr _ hx.1.le)

private lemma one_val (x : ℝ) (_ : 0 ≤ x) : one.val x = 1 := by
  simp [one, Pieces.val, pick, Quad.val]

theorem qMass_cast {a : ℚ} (ha : 0 ≤ a) : (qMass a : ℝ) = mass a := by
  simp only [qMass, Rat.cast_add]
  rw [area_eq _ _ _ _ (by norm_num) (fun _ => plus_val) one_val,
      area_eq _ _ _ _ ha (fun _ => minus_val) one_val]
  simp [mass]

theorem qSquares_cast {b : ℚ} (hb : 0 ≤ b) : (qSquares b : ℝ) = squares b := by
  have hr (x : ℝ) (_ : 0 ≤ x) : (rampAt 0 false).val x = Row.ramp x := by
    simp [rampAt_val]
  simp only [qSquares, Rat.cast_add, Rat.cast_mul]
  rw [area_eq _ _ _ _ (by norm_num) (fun _ => plus_val) (fun _ => plus_val),
    area_eq _ _ _ _ hb (fun _ => minus_val) (fun _ => minus_val),
    area_eq _ _ _ _ (by norm_num) hr hr]
  norm_num [squares, sq]

theorem qOverlap_cast {a b : ℚ} (ha : 0 ≤ a) : (qOverlap a b : ℝ) = overlap a b := by
  simp only [qOverlap, Rat.cast_add]
  rw [area_eq _ _ _ _ (by norm_num) (fun _ => plus_val) (fun x _ => rampAt_val b false x),
    area_eq _ _ _ _ ha (fun _ => minus_val) (fun x _ => rampAt_val b true x)]
  simp [overlap]

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem all_cells : chain 0 ends = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem last_cell : good 50 50 false = true := by decide +kernel

private lemma chain_covers {t : ℝ} (ht : t < 50) (a : ℚ) (bs : List ℚ)
    (h : chain a bs = true) (ha : (a : ℝ) ≤ t) :
    ∃ i j : ℚ, 0 ≤ i ∧ i ≤ j ∧ j ≤ 50 ∧ i ≤ t ∧ t ≤ j ∧ good i j true = true := by
  induction bs generalizing a with
  | nil =>
    simp [chain] at h
    subst a
    norm_num at ha
    linarith
  | cons b bs ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨ha₀, hab, hb⟩, hgood⟩, htail⟩
    rcases le_or_gt t b with h | h
    · exact ⟨a, b, ha₀, hab, hb, ha, h, hgood⟩
    · exact ih _ htail h.le

/-- Every nonnegative position belongs to a certified cell. The `near` flag selects
the bound for the overlap with the left ramp. -/
theorem exists_cell {t : ℝ} (ht : 0 ≤ t) :
    ∃ (a b : ℚ) (near : Bool), 0 ≤ a ∧ b ≤ 50 ∧ (a : ℝ) ≤ min t 50 ∧
      min t 50 ≤ b ∧ (near = true → t ≤ b) ∧ good a b near = true := by
  rcases lt_or_ge t 50 with ht' | ht'
  · obtain ⟨a, b, ha, _, hb, hat, htb, h⟩ := chain_covers ht' 0 ends all_cells (by simpa using ht)
    exact ⟨a, b, true, ha, hb, by simpa [min_eq_left ht'.le] using hat,
      by simpa [min_eq_left ht'.le] using htb, fun _ => htb, h⟩
  · exact ⟨50, 50, false, by norm_num, le_rfl, by simp [min_eq_right ht'],
      by simp [min_eq_right ht'], by simp, last_cell⟩

theorem cell_inequalities {a b : ℚ} {near : Bool} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : good a b near = true) :
    let A := 99 / 100 * mass a - (cost : ℝ)
    let V := squares b - 2 * (99 / 100) / 48 * (if near then overlap a b else 0)
    0 < A ∧ 2001 / 1000 * V + 1165 / 1000 ≤ A ^ 2 := by
  simp only [good, decide_eq_true_eq] at h
  cases near <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
  all_goals
    rw [← qMass_cast ha, ← qSquares_cast hb]
    try rw [← qOverlap_cast ha]
    exact ⟨by simpa using (Rat.cast_lt (K := ℝ)).mpr h.1,
      by simpa using (Rat.cast_le (K := ℝ)).mpr h.2⟩

end ErdosSwarm.Erdos530Gap.WindowQuadrature
