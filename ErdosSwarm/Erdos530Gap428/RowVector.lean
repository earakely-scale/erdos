import ErdosSwarm.Erdos530Gap428.RowTables

/-!
# The ordinates of one cell as one packed number

For cell `i`, the integers `num scoreP scoreQ i j` at the nodes `j` after the
center are a window `rightW i` of the forward tables, placed at index
`i + 1343`. Its packed value is a combination of three packed tables with
coefficients depending on `i` and one ramp starting at index `531 - i`
(`ev_rightW`).
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset Packed

/-- The score tables without their entry at distance zero. -/
def winP (m : ℕ) : ℕ := if 0 < m then scoreP m else 0
def winQ (m : ℕ) : ℕ := if 0 < m then scoreQ m else 0

theorem winP_lt (m : ℕ) : winP m < 2 ^ 40 := by
  unfold winP
  split_ifs
  · exact (score_lt m).1
  · norm_num

theorem winQ_lt (m : ℕ) : winQ m < 2 ^ 40 := by
  unfold winQ
  split_ifs
  · exact (score_lt m).2
  · norm_num

/-- The ordinate integers of cell `i` at distance `m` after the center. -/
def rightW (i m : ℕ) : ℕ :=
  (5432 - Cn i - (i - 531) - (m - (531 - i))) * winP m + 2 * Cn (i - 1) * winQ m

theorem ev_rightW {P0 P1 Q0 : ℕ} (hP0 : P0 = ev 96 winP 1344)
    (hP1 : P1 = ev 96 (fun m => m * winP m) 1344) (hQ0 : Q0 = ev 96 winQ 1344)
    {i : ℕ} (hi : i < 1891) :
    ev 96 (rightW i) 1344 =
      (5432 - Cn i - (i - 531)) * P0 -
          ((P1 - P1 % 2 ^ (96 * (531 - i))) - (531 - i) * (P0 - P0 % 2 ^ (96 * (531 - i)))) +
        2 * Cn (i - 1) * Q0 := by
  have hr : 531 - i ≤ 1344 := by omega
  have hp : ∀ k < 1344, winP k < 2 ^ 96 := fun k _ => lt_trans (winP_lt k) (by norm_num)
  have hp1 : ∀ k < 1344, (fun m => m * winP m) k < 2 ^ 96 := fun k hk =>
    lt_of_le_of_lt (Nat.mul_le_mul hk.le (winP_lt k).le) (by norm_num)
  have hγ : 1344 ≤ 5432 - Cn i - (i - 531) := by unfold Cn; omega
  have h₁ : ev 96 (fun m => (5432 - Cn i - (i - 531)) * winP m - (m - (531 - i)) * winP m) 1344 =
      (5432 - Cn i - (i - 531)) * ev 96 winP 1344 -
        ev 96 (fun m => (m - (531 - i)) * winP m) 1344 := by
    rw [ev_sub (f := fun m => (5432 - Cn i - (i - 531)) * winP m)
      (g := fun m => (m - (531 - i)) * winP m)
      (fun k hk => Nat.mul_le_mul_right _ (by omega)), ev_const_mul]
  have h₂ : rightW i = fun m => ((5432 - Cn i - (i - 531)) * winP m -
      (m - (531 - i)) * winP m) + 2 * Cn (i - 1) * winQ m :=
    funext fun m => by rw [rightW, Nat.sub_mul]
  rw [hP0, hP1, hQ0, h₂, ev_add, h₁, ev_const_mul, ev_tsub_mul 96 winP hr, ev_mod hp1 hr,
    ev_mod hp hr]

/-- The window tables read backwards: index `t` holds distance `1343 - t`. -/
def revP (t : ℕ) : ℕ := if t < 1344 then winP (1343 - t) else 0
def revQ (t : ℕ) : ℕ := if t < 1344 then winQ (1343 - t) else 0

theorem revP_lt (t : ℕ) : revP t < 2 ^ 40 := by
  unfold revP
  split_ifs
  · exact winP_lt _
  · norm_num

/-- The ordinate integers of cell `i` at distance `1343 - t` before the center. -/
def leftW (i t : ℕ) : ℕ :=
  (Cn (i - 1) + (i - 534 - min (i - 534) 1344) + (min (i - 534) 1344 - 1343)) * revP t +
      (t - (1343 - min (i - 534) 1344)) * revP t +
    2 * (2716 - Cn i) * revQ t

theorem ev_leftW {P0r P1r Q0r : ℕ} (hP0 : P0r = ev 96 revP 1344)
    (hP1 : P1r = ev 96 (fun t => t * revP t) 1344) (hQ0 : Q0r = ev 96 revQ 1344) (i : ℕ) :
    ev 96 (leftW i) 1344 =
      (Cn (i - 1) + (i - 534 - min (i - 534) 1344) + (min (i - 534) 1344 - 1343)) * P0r +
          ((P1r - P1r % 2 ^ (96 * (1343 - min (i - 534) 1344))) -
            (1343 - min (i - 534) 1344) *
              (P0r - P0r % 2 ^ (96 * (1343 - min (i - 534) 1344)))) +
        2 * (2716 - Cn i) * Q0r := by
  have hr : 1343 - min (i - 534) 1344 ≤ 1344 := by omega
  have hp : ∀ k < 1344, revP k < 2 ^ 96 := fun k _ => lt_trans (revP_lt k) (by norm_num)
  have hp1 : ∀ k < 1344, (fun m => m * revP m) k < 2 ^ 96 := fun k hk =>
    lt_of_le_of_lt (Nat.mul_le_mul hk.le (revP_lt k).le) (by norm_num)
  have h₂ : leftW i = fun t =>
      ((Cn (i - 1) + (i - 534 - min (i - 534) 1344) + (min (i - 534) 1344 - 1343)) * revP t +
        (t - (1343 - min (i - 534) 1344)) * revP t) + 2 * (2716 - Cn i) * revQ t := rfl
  rw [hP0, hP1, hQ0, h₂, ev_add, ev_add, ev_const_mul, ev_const_mul, ev_tsub_mul 96 revP hr,
    ev_mod hp1 hr, ev_mod hp hr]

theorem table_lt {fwd : Bool} {T : ℕ} (h : tableOK fwd T = true) : T < 2 ^ (40 * 1344) := by
  rw [tableOK, Bool.and_eq_true] at h
  exact Nat.ble_eq.mp h.1

theorem tableP_lt : tableP < 2 ^ (40 * 1344) := table_lt tableP_ok

theorem tableQ_lt : tableQ < 2 ^ (40 * 1344) := table_lt tableQ_ok

theorem scoreP_eq_zero {m : ℕ} (hm : 1344 ≤ m) : scoreP m = 0 := digit_eq_zero tableP_lt hm

theorem scoreQ_eq_zero {m : ℕ} (hm : 1344 ≤ m) : scoreQ m = 0 := digit_eq_zero tableQ_lt hm

/-- The value at the center. -/
def center (i : ℕ) : ℕ := min (numLeft scoreP scoreQ i i) (numRight scoreP scoreQ i i)

/-- The right window with the center at its index zero. -/
def rightC (i m : ℕ) : ℕ := rightW i m + if m = 0 then center i else 0

/-- The ordinate integers of cell `i`; node `j` is at index `j + 1343`. -/
def numsh (i t : ℕ) : ℕ :=
  (if i + 1343 ≤ t then rightC i (t - (i + 1343)) else 0) + if i ≤ t then leftW i (t - i) else 0

theorem numsh_node {i j : ℕ} (hi : i < 1891) :
    numsh i (j + 1343) = num scoreP scoreQ i j := by
  unfold numsh num
  rcases Nat.lt_trichotomy i j with h | h | h
  · -- after the center
    have hg : gapN j i = j - i := by unfold gapN; omega
    have hL : leftW i (j + 1343 - i) = 0 := by
      have : ¬ j + 1343 - i < 1344 := by omega
      simp [leftW, revP, revQ, this]
    rw [if_pos (by omega), if_pos (by omega), if_pos h, hL, add_zero, rightC,
      if_neg (by omega), add_zero, show j + 1343 - (i + 1343) = j - i by omega, rightW,
      numRight, hg, winP, winQ, if_pos (by omega), if_pos (by omega)]
    rcases Nat.lt_or_ge (j - i) 1344 with hm | hm
    · have : 5432 - Cn i - (i - 531) - (j - i - (531 - i)) = 5432 - Cn i - Cn (j + 1) := by
        unfold Cn
        omega
      rw [this]
    · rw [scoreP_eq_zero hm, scoreQ_eq_zero hm]
      simp
  · -- at the center
    subst h
    have hL : leftW i (i + 1343 - i) = 0 := by
      simp [leftW, revP, revQ, winP, winQ]
    rw [if_pos (le_refl _), if_pos (by omega), if_neg (lt_irrefl _), if_neg (lt_irrefl _), hL,
      add_zero, rightC, Nat.sub_self, if_pos rfl, rightW, winP, winQ, if_neg (lt_irrefl _),
      if_neg (lt_irrefl _), center]
    simp
  · -- before the center
    have hg : gapN j i = i - j := by unfold gapN; omega
    have h₁ : ¬ i + 1343 ≤ j + 1343 := by omega
    have h₂ : ¬ i < j := by omega
    rw [if_neg h₁, zero_add, if_neg h₂, if_pos h, numLeft, hg]
    rcases Nat.lt_or_ge (i - j) 1344 with hm | hm
    · have ht : j + 1343 - i < 1344 := by omega
      have hrev : 1343 - (j + 1343 - i) = i - j := by omega
      have h₃ : i ≤ j + 1343 := by omega
      have h₄ : 0 < i - j := by omega
      rw [if_pos h₃, leftW, revP, revQ, if_pos ht, if_pos ht, hrev, winP, winQ,
        if_pos h₄, if_pos h₄, ← add_mul]
      have : Cn (i - 1) + (i - 534 - min (i - 534) 1344) + (min (i - 534) 1344 - 1343) +
          (j + 1343 - i - (1343 - min (i - 534) 1344)) = Cn (i - 1) + Cn (j - 2) := by
        unfold Cn
        omega
      rw [this]
    · rw [scoreP_eq_zero hm, scoreQ_eq_zero hm]
      by_cases hij : i ≤ j + 1343
      · omega
      · rw [if_neg hij]
        simp

end ErdosSwarm.Erdos530Gap428
