import ErdosSwarm.Erdos530Gap78.GridBox
import ErdosSwarm.Erdos530Gap78.GridCheck
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Lower scores for a block of grid peaks

The signed distance from the peak at offset t is p + t in the rightward
orientation and p − t in the leftward orientation. A block ending outside
the profile earns the full kernel weight. Otherwise the smallest possible
inward distance gives an upper bound on the amount subtracted from the score.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

noncomputable section

/-- Multiplication by 12000 clears both denominators in the linear
interpolation. This formula includes the zero tail of the profile. -/
theorem profile_grid78 (n : ℕ) :
    12000 * profile ((n : ℝ) / 24) =
      ((12 - n % 12 : ℕ) : ℝ) * profileHeights.getD (n / 12) 0 +
      ((n % 12 : ℕ) : ℝ) * profileHeights.getD (n / 12 + 1) 0 := by
  have hf : ⌊2 * ((n : ℝ) / 24)⌋₊ = n / 12 := by
    rw [show 2 * ((n : ℝ) / 24) = (n : ℝ) / (12 : ℕ) by push_cast; ring,
      Nat.floor_div_eq_div]
  have hdiv : (n : ℝ) = 12 * ((n / 12 : ℕ) : ℝ) + ((n % 12 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 12).symm
  rw [profile_interp (by positivity), hf, Nat.cast_sub (Nat.mod_lt n (by norm_num)).le]
  push_cast
  linear_combination (profileHeights.getD (n / 12 + 1) 0 - profileHeights.getD (n / 12) 0) * hdiv

/-- The two natural-number floors used for the node score are conservative. -/
theorem score_floors_le78 (k c : ℕ) :
    ((6144000 * (7999 * 2 ^ 24 * k * c / (1000 * 6000 * 24000)) / 2 ^ 24 : ℕ) : ℝ) ≤
      6144000 * ((7999 / 1000) * ((k : ℝ) / 6000) * ((c : ℝ) / 24000)) := by
  let s := 7999 * 2 ^ 24 * k * c / (1000 * 6000 * 24000)
  have h₁ : (s : ℝ) * (1000 * 6000 * 24000) ≤ 7999 * 2 ^ 24 * (k : ℝ) * c := by
    exact_mod_cast Nat.div_mul_le_self (7999 * 2 ^ 24 * k * c) (1000 * 6000 * 24000)
  have h₂ : ((6144000 * s / 2 ^ 24 : ℕ) : ℝ) * 2 ^ 24 ≤ 6144000 * (s : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (6144000 * s) (2 ^ 24)
  change ((6144000 * s / 2 ^ 24 : ℕ) : ℝ) ≤ _
  linarith only [h₁, h₂]

/-- A peak specified by its nonnegative inward distance from the centre. -/
def peakAt78 (i : ℤ) (right : Bool) (p : ℕ) : Option (Bool × ℤ) :=
  some (right, if right then i - p else i + p)

theorem nodeScore_peakAt78 (i t : ℤ) (right : Bool) (p : ℕ) :
    nodeScore i (peakAt78 i right p) (i + t) =
      let r := (p : ℤ) + if right then t else -t
      if r < 0 then gridWeight t else gridWeight t * (1 + fLow i - eProf r) / 2 := by
  have hr : i + t - (i - ↑p) = (p : ℤ) + t := by omega
  have hl : i + ↑p - (i + t) = (p : ℤ) + -t := by omega
  cases right <;> simp only [peakAt78, nodeScore, Bool.false_eq_true, if_false, if_true,
    hr, hl, add_sub_cancel_left]

/-- On the half-grid the innermost of the three neighbouring profile values
is attained at i + 1, also at the left boundary and on the zero plateau. -/
theorem fLow_half78 {i : ℕ} (hi : i ≤ 384) :
    fLow (i : ℤ) = profile (((i : ℝ) + 1) / 24) := by
  have hir : (i : ℝ) ≤ 384 := by exact_mod_cast hi
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  unfold fLow
  rw [if_pos (by omega : (i : ℤ) + 1 ≤ 768)]
  push_cast
  rw [psi_left (x := (i : ℝ) / 24) (by positivity) (by linarith only [hir]),
    psi_left (x := ((i : ℝ) + 1) / 24) (by positivity) (by linarith only [hir])]
  rw [min_eq_right (profile_anti (a := (i : ℝ) / 24) (b := ((i : ℝ) + 1) / 24)
    (by positivity) (by linarith))]
  apply min_eq_right
  split_ifs with hp
  · have hp' : (1 : ℝ) ≤ i := by exact_mod_cast hp
    rw [psi_left (by linarith) (by linarith)]
    exact profile_anti (by linarith) (by linarith)
  · exact profile_le_one_of_nonneg (by positivity)

theorem eProf_antitone78 : Antitone eProf := by
  intro a b hab
  unfold eProf
  apply profile_anti
  · apply div_nonneg _ (by norm_num)
    exact_mod_cast le_max_left 0 (a - 2)
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast max_le_max_left 0 (sub_le_sub_right hab 2)

theorem eProf_far78 {r : ℤ} (hr : 98 ≤ r) : eProf r = 0 := by
  unfold eProf
  apply profile_far
  have h : (96 : ℝ) ≤ ((max 0 (r - 2) : ℤ) : ℝ) := by exact_mod_cast (show (96 : ℤ) ≤ _ by omega)
  linarith

theorem nodeScore_nonneg78 {i : ℕ} (hi : i ≤ 384) (peak : Option (Bool × ℤ)) (j : ℤ) :
    0 ≤ nodeScore (i : ℤ) peak j := by
  have hf : 0 ≤ fLow (i : ℤ) := by
    rw [fLow_half78 hi]
    have hh := profile_anti (a := ((i : ℝ) + 1) / 24) (by positivity)
      (le_max_right 4 (((i : ℝ) + 1) / 24))
    rwa [profile_far (le_max_left 4 _)] at hh
  have he (r : ℤ) : eProf r ≤ 1 := profile_le_one_of_nonneg (by
    have : (0 : ℝ) ≤ ((max 0 (r - 2) : ℤ) : ℝ) := by exact_mod_cast le_max_left 0 (r - 2)
    positivity)
  cases peak with
  | none => exact div_nonneg (mul_nonneg (gridWeight_nonneg _) (by linarith)) (by norm_num)
  | some v =>
    rcases v with ⟨right, k⟩
    let r := if right then j - k else k - j
    change 0 ≤ if r < 0 then _ else gridWeight _ * (1 + fLow _ - eProf r) / 2
    split
    · exact gridWeight_nonneg _
    · exact div_nonneg (mul_nonneg (gridWeight_nonneg _) (by linarith only [hf, he r])) (by norm_num)

/-- The interval bound of the integer replay. When the greatest signed
distance is negative every node in the block is exterior. Otherwise the
left endpoint, clamped at zero, bounds the profile of every interior node. -/
theorem block_nodeScore_le78 {i t : ℤ} (right : Bool) {p lo hi : ℕ}
    (hlo : lo ≤ p) (hhi : p ≤ hi) {F : ℝ} (hF : F ≤ fLow i) (hF1 : F ≤ 1) :
    gridWeight t *
      (if (hi : ℤ) + (if right then t else -t) < 0 then 1
       else (1 + F - eProf (max 0 ((lo : ℤ) + if right then t else -t))) / 2) ≤
      nodeScore i (peakAt78 i right p) (i + t) := by
  rw [nodeScore_peakAt78]
  set s := if right then t else -t
  dsimp only
  split_ifs with hmax hr hr
  · simp
  · omega
  · have he := eProf_nonneg (max 0 ((lo : ℤ) + s))
    simpa using mul_le_mul_of_nonneg_left (show (1 + F - eProf (max 0 ((lo : ℤ) + s))) / 2 ≤ 1
      by linarith only [he, hF1]) (gridWeight_nonneg t)
  · have he := eProf_antitone78 (show max 0 ((lo : ℤ) + s) ≤ (p : ℤ) + s by omega)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [he, hF]) (gridWeight_nonneg t)

/-- A lower bound on the centre height and the envelope at the first
possible inward distance give the integer score used in the box test. -/
theorem block_floor_le78 {i t : ℤ} (right : Bool) {p lo hi : ℕ}
    (hlo : lo ≤ p) (hhi : p ≤ hi) {k f e : ℕ}
    (hk : (k : ℝ) = 6000 * gridWeight t) (hf : (f : ℝ) / 12000 ≤ fLow i)
    (hf1 : f ≤ 12000) (he : (e : ℝ) = 12000 * eProf (max 0 ((lo : ℤ) + if right then t else -t)))
    (he1 : e ≤ 12000) :
    let c := if (hi : ℤ) + (if right then t else -t) < 0 then 24000 else 12000 + f - e
    ((6144000 * (7999 * 2 ^ 24 * k * c / (1000 * 6000 * 24000)) / 2 ^ 24 : ℕ) : ℝ) ≤
      6144000 * (sCoef * nodeScore i (peakAt78 i right p) (i + t)) := by
  dsimp only
  set s := if right then t else -t
  let c := if (hi : ℤ) + s < 0 then 24000 else 12000 + f - e
  have hc : (c : ℝ) / 24000 = if (hi : ℤ) + s < 0 then 1
      else (1 + (f : ℝ) / 12000 - eProf (max 0 ((lo : ℤ) + s))) / 2 := by
    unfold c
    split_ifs
    · norm_num
    · rw [Nat.cast_sub (by omega), Nat.cast_add]
      push_cast
      linarith only [he]
  have hf' : (f : ℝ) ≤ 12000 := by exact_mod_cast hf1
  have hreal := block_nodeScore_le78 (i := i) (t := t) right hlo hhi hf
    (by linarith only [hf'])
  change gridWeight t * (if (hi : ℤ) + s < 0 then 1 else _) ≤ _ at hreal
  calc _ ≤ 6144000 * ((7999 / 1000) * ((k : ℝ) / 6000) * ((c : ℝ) / 24000)) :=
        score_floors_le78 k c
    _ = 6144000 * (sCoef * (gridWeight t * (if (hi : ℤ) + s < 0 then 1
          else (1 + (f : ℝ) / 12000 - eProf (max 0 ((lo : ℤ) + s))) / 2))) := by
        rw [hk, hc]
        unfold sCoef
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hreal (by norm_num [sCoef])) (by norm_num)

/-- The integer profile used by the checker equals the real interpolant in
units of 1/12000, including the zero values beyond its support. -/
theorem node78_real (n : ℕ) : (node78 n : ℝ) = 12000 * profile ((n : ℝ) / 24) := by
  have heights (q : ℕ) : (heights78 q : ℝ) = profileHeights.getD q 0 := by
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | q <;> simp [heights78, profileHeights]
  simp only [node78, profile_grid78, Nat.cast_add, Nat.cast_mul, heights]
  ring

private theorem node78_le (n : ℕ) : node78 n ≤ 12000 := by
  have h := profile_le_one_of_nonneg (x := (n : ℝ) / 24) (by positivity)
  exact_mod_cast (show (node78 n : ℝ) ≤ 12000 by rw [node78_real]; linarith only [h])

/-- At offset index s the two integer floors and the outward rounding of the
peak block give a lower bound for the actual score, at every centre i ≤ last. -/
theorem z78_le_score {i last : ℕ} (hil : i ≤ last) (hl : last ≤ 384)
    (lo s : ℕ) (right : Bool) {l p e : ℕ} (hlp : l ≤ p) (hpe : p ≤ e) :
    (z78 lo (node78 (last + 1)) l e right s : ℝ) ≤
      6144000 * (sCoef * nodeScore i (peakAt78 i right p) ((i : ℤ) + ((s : ℤ) - lo))) := by
  let t : ℤ := (s : ℤ) - lo
  let r := (l : ℤ) + if right then t else -t
  let f := node78 (last + 1)
  let k := ker78 ((s - lo) + (lo - s))
  have hk : (k : ℝ) = 6000 * gridWeight t := by
    rw [← gridWeight_nat78]
    have hd : t.natAbs = (s - lo) + (lo - s) := by dsimp [t]; omega
    dsimp only [k]
    rw [ker78_eq, hd]
    congr 1
    by_cases ht : t = 0
    · rw [if_pos ht]
      have : (s - lo) + (lo - s) = 0 := by rw [← hd, ht]; rfl
      rw [this]
    · rw [if_neg ht]
      have : 1 ≤ (s - lo) + (lo - s) := by rw [← hd]; omega
      rw [Nat.sub_eq_zero_of_le this, Nat.mul_zero]
  have hf : (f : ℝ) / 12000 ≤ fLow (i : ℤ) := by
    rw [fLow_half78 (hil.trans hl)]
    dsimp only [f]
    rw [node78_real, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by norm_num)]
    have h : (i : ℝ) ≤ last := by exact_mod_cast hil
    exact profile_anti (by positivity) (by linarith only [h])
  have henv : (node78 (r.toNat - 2) : ℝ) = 12000 * eProf (max 0 r) := by
    have hr : max 0 (max 0 r - 2) = ((r.toNat - 2 : ℕ) : ℤ) := by omega
    rw [node78_real, eProf, hr, Int.cast_natCast]
  have hc : coef78 lo f l e right s =
      if (e : ℤ) + (if right then t else -t) < 0 then 24000
      else 12000 + f - node78 (r.toNat - 2) := by
    cases right
    · simp only [coef78_false, Bool.false_eq_true, if_false, r, t]
      simp only [show ((e : ℤ) + -((s : ℤ) - lo) < 0) ↔ e + lo < s by omega,
        show ((l : ℤ) + -((s : ℤ) - lo)).toNat = l + lo - s by omega]
    · simp only [coef78_true, if_true, r, t]
      simp only [show ((e : ℤ) + ((s : ℤ) - lo) < 0) ↔ e + s < lo by omega,
        show ((l : ℤ) + ((s : ℤ) - lo)).toNat = l + s - lo by omega]
  have h := block_floor_le78 (i := (i : ℤ)) (t := t) right hlp hpe
    hk hf (node78_le _) henv (node78_le _)
  change (z78 lo f l e right s : ℝ) ≤ _
  rw [z78_eq, hc]
  exact h

/-- For a peak at distance at least 217, all nonzero weights see inward
distance at least 98. This includes the endpoint p = 217 used in the table. -/
theorem nodeScore_far_peak78 {i : ℤ} (right : Bool) {p : ℕ} (hp : 217 ≤ p) (j : ℤ) :
    nodeScore i (peakAt78 i right p) j = nodeScore i none j := by
  let t := j - i
  have hj : j = i + t := by dsimp [t]; omega
  rw [hj, nodeScore_peakAt78]
  change (if (p : ℤ) + _ < 0 then _ else _) = gridWeight (i + t - i) * (1 + fLow i) / 2
  rw [show i + t - i = t by omega]
  by_cases ht : |t| ≤ 119
  · have ht' := abs_le.mp ht
    have hr : 98 ≤ (p : ℤ) + (if right then t else -t) := by split <;> omega
    rw [if_neg (by omega), eProf_far78 hr, sub_zero]
  · have hreal : (120 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast (show (120 : ℤ) ≤ |t| by omega)
    have hw := gridWeight_scaled78 t
    rw [max_eq_left (by linarith only [hreal]), if_neg (by intro h; simp [h] at ht)] at hw
    have hzero : gridWeight t = 0 := by linarith only [hw]
    simp [hzero]

/-- Every admissible peak, including the zero-profile row, is represented by
one orientation and an inward distance in the checked range 0 through 217. -/
theorem admissible_peak_represented78 {i : ℤ} {peak : Option (Bool × ℤ)}
    (hp : Admissible i peak) :
    ∃ (right : Bool) (p : ℕ), p ≤ 217 ∧
      ∀ j, nodeScore i peak j = nodeScore i (peakAt78 i right p) j := by
  cases peak with
  | none => exact ⟨true, 217, le_rfl, fun j => (nodeScore_far_peak78 true le_rfl j).symm⟩
  | some v =>
    rcases v with ⟨right, k⟩
    let d := if right then (i - k).toNat else (k - i).toNat
    have hd : some (right, k) = peakAt78 i right d := by
      cases right <;> simp_all [Admissible, peakAt78, d]
    rw [hd]
    rcases le_or_gt d 217 with h | h
    · exact ⟨right, d, h, fun _ => rfl⟩
    · exact ⟨right, 217, le_rfl, fun j => (nodeScore_far_peak78 right h.le j).trans
        (nodeScore_far_peak78 right le_rfl j).symm⟩

end

end ErdosSwarm.Erdos530Gap78
