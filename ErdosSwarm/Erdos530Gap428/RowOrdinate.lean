import ErdosSwarm.Erdos530Gap428.RowReduction

/-!
# Integer lower bounds for the grid ordinates of the 1/135 row of Erdős #530

At node differences the two directed weights are integers over 134400
(`weight_nodes`), the cut distribution is an integer over 2716 (`cdf_node`),
and a natural number `z` is at most `2²⁰` times a rounded score as soon as it
lies below each of the 135 envelope lines (`le_score`). `num_le` combines them:
for any two tables `P`, `Q` below the forward and reverse scores, `num P Q i j`
is at most `5432 · 2²⁰` times the ordinate of cell `i` at node `j` before its
last rounding. This is the hypothesis `hnum` of `row_of_facts`.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset

/-- `134400 · weight fwd (m / 28)`. -/
def wDir (fwd : Bool) (m : ℕ) : ℕ :=
  if fwd then
    134 * (1344 - m) + 1342 * (672 - m) + 5080 * (336 - m) + 18696 * (168 - m) +
      47376 * (84 - m) + 101600 * (42 - m) + 68064 * (14 - m) + 583145472 * (1 - m)
  else
    4 * (672 - m) + 1392 * (336 - m) + 1352 * (168 - m) +
      11504 * (84 - m) + 77440 * (42 - m) + 36096 * (14 - m) + 538288128 * (1 - m)

private theorem tent_nat' (d m : ℕ) (hd : 0 < d) :
    max (1 - (m : ℚ) / d) 0 = ((d - m : ℕ) : ℚ) / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rcases Nat.le_total m d with h | h
  · rw [Nat.cast_sub h, max_eq_left, sub_div, div_self hd'.ne']
    rw [sub_nonneg, div_le_one hd']
    exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, one_le_div hd']
    exact_mod_cast h

private theorem weight_eq (fwd : Bool) (v : ℚ) :
    weight fwd v = (windows.map fun w : ℕ × ℚ × ℚ =>
      (if fwd then w.2.1 else w.2.2) * max (1 - 28 * |v| / (w.1 : ℚ)) 0).sum := by
  simp only [weight, Rat.cast_id]

private theorem windows_pos' : ∀ w ∈ windows, 0 < w.1 := by
  simp [windows]

/-- A directed weight at a difference of two nodes. -/
theorem weight_nodes (fwd : Bool) (j k : ℕ) :
    weight fwd ((j : ℚ) / 28 - (k : ℚ) / 28) = (wDir fwd (gapN j k) : ℚ) / 134400 := by
  have habs : 28 * |(j : ℚ) / 28 - (k : ℚ) / 28| = (gapN j k : ℚ) := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 28),
      mul_div_cancel₀ _ (by norm_num : (28 : ℚ) ≠ 0)]
    rcases Nat.le_total j k with h | h
    · rw [show gapN j k = k - j by unfold gapN; omega, Nat.cast_sub h, abs_of_nonpos]
      · ring
      · rw [sub_nonpos]
        exact_mod_cast h
    · rw [show gapN j k = j - k by unfold gapN; omega, Nat.cast_sub h, abs_of_nonneg]
      rw [sub_nonneg]
      exact_mod_cast h
  have step : (windows.map fun w : ℕ × ℚ × ℚ => (if fwd then w.2.1 else w.2.2) *
      max (1 - 28 * |(j : ℚ) / 28 - (k : ℚ) / 28| / (w.1 : ℚ)) 0) =
      windows.map fun w : ℕ × ℚ × ℚ =>
        (if fwd then w.2.1 else w.2.2) * (((w.1 - gapN j k : ℕ) : ℚ) / w.1) :=
    List.map_congr_left fun w hw => by rw [habs, tent_nat' _ _ (windows_pos' w hw)]
  rw [weight_eq, step]
  cases fwd
  · simp only [windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wDir,
      Bool.false_eq_true, if_false]
    push_cast
    ring
  · simp only [windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wDir,
      if_true]
    push_cast
    ring

theorem le_envelope {z w : ℚ} (h : ∀ l : ℕ, l < 135 → z ≤ l + w / (l + 1)) :
    z ≤ envelope w := by
  unfold envelope
  rw [Finset.le_inf'_iff]
  intro l _
  exact h l.val l.isLt

/-- A natural number below all 135 envelope lines is below `2²⁰` times the
rounded score. -/
theorem le_score (fwd : Bool) (j k z : ℕ)
    (h : ∀ l < 135, z * (13440000 * (l + 1)) ≤
      2 ^ 20 * 3689 * (134400 * l * (l + 1) + wDir fwd (gapN j k))) :
    (z : ℚ) / 2 ^ 20 ≤ roundDown (s * g fwd ((j : ℚ) / 28 - (k : ℚ) / 28)) := by
  have key : (z : ℚ) / (2 ^ 20 * s) ≤ envelope ((wDir fwd (gapN j k) : ℚ) / 134400) := by
    refine le_envelope fun l hl => ?_
    have hq : (z : ℚ) * (13440000 * (l + 1)) ≤
        2 ^ 20 * 3689 * (134400 * l * (l + 1) + wDir fwd (gapN j k)) := by
      exact_mod_cast h l hl
    have hl1 : (0 : ℚ) < l + 1 := by positivity
    have e : (l : ℚ) + (wDir fwd (gapN j k) : ℚ) / 134400 / (l + 1) =
        (134400 * l * (l + 1) + wDir fwd (gapN j k)) / (134400 * (l + 1)) := by
      field_simp
    rw [e, s, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hs : (0 : ℚ) < 2 ^ 20 * s := by
    rw [s]
    norm_num
  have h' : (z : ℚ) ≤ 2 ^ 20 * (s * g fwd ((j : ℚ) / 28 - (k : ℚ) / 28)) := by
    rw [g, weight_nodes, ← mul_assoc]
    rw [div_le_iff₀ hs] at key
    linarith
  have := le_roundDown (x := s * g fwd ((j : ℚ) / 28 - (k : ℚ) / 28)) (z := (z : ℤ))
    (by rw [Int.cast_natCast]; exact h')
  rwa [Int.cast_natCast] at this

/-- `2716` times the cut distribution at node `k`. -/
def Cn (k : ℕ) : ℕ := min 2716 (k - 532)

theorem Cn_le (k : ℕ) : Cn k ≤ 2716 := min_le_left _ _

theorem cdf_node (k : ℕ) : cdf ((k : ℚ) / 28) = (Cn k : ℚ) / 2716 := by
  unfold cdf
  have e : ((k : ℚ) / 28 - 19) / 97 = ((k : ℚ) - 532) / 2716 := by ring
  rw [e]
  rcases Nat.lt_or_ge k 532 with h | h
  · have hk : (k : ℚ) - 532 ≤ 0 := by
      have : (k : ℚ) < 532 := by exact_mod_cast h
      linarith
    have hC : Cn k = 0 := by unfold Cn; omega
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hk (by norm_num)),
      min_eq_right (by norm_num), hC]
    simp
  · have hk : (0 : ℚ) ≤ (k : ℚ) - 532 := by
      have : (532 : ℚ) ≤ k := by exact_mod_cast h
      linarith
    rw [max_eq_right (div_nonneg hk (by norm_num))]
    rcases Nat.lt_or_ge k 3248 with h' | h'
    · have hC : Cn k = k - 532 := by unfold Cn; omega
      have hk' : ((k : ℚ) - 532) / 2716 ≤ 1 := by
        have : (k : ℚ) < 3248 := by exact_mod_cast h'
        rw [div_le_one (by norm_num)]
        linarith
      rw [min_eq_right hk', hC, Nat.cast_sub h]
      norm_num
    · have hC : Cn k = 2716 := by unfold Cn; omega
      have hk' : 1 ≤ ((k : ℚ) - 532) / 2716 := by
        have : (3248 : ℚ) ≤ k := by exact_mod_cast h'
        rw [one_le_div (by norm_num)]
        linarith
      rw [min_eq_left hk', hC]
      norm_num

theorem cdf_node_succ (k : ℕ) : cdf ((k : ℚ) / 28 + 1 / 28) = (Cn (k + 1) : ℚ) / 2716 := by
  rw [← cdf_node]
  congr 1
  push_cast
  ring

theorem cdf_node_pred (k : ℕ) : cdf ((k : ℚ) / 28 - 1 / 28) = (Cn (k - 1) : ℚ) / 2716 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    norm_num [cdf, Cn]
  · rw [← cdf_node, Nat.cast_sub h]
    congr 1
    push_cast
    ring

theorem cdf_node_pred_two (k : ℕ) :
    cdf ((k : ℚ) / 28 - 2 / 28) = (Cn (k - 2) : ℚ) / 2716 := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have hC : Cn (k - 2) = 0 := by unfold Cn; omega
    have hk : (k : ℚ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp h
    have hneg : ((k : ℚ) / 28 - 2 / 28 - 19) / 97 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    rw [hC, cdf, max_eq_left hneg, min_eq_right (by norm_num)]
    simp
  · rw [← cdf_node, Nat.cast_sub h]
    congr 1
    push_cast
    ring

/-- The right branch, for nodes after the center. -/
def numRight (P Q : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (5432 - Cn i - Cn (j + 1)) * P (gapN j i) + 2 * Cn (i - 1) * Q (gapN j i)

/-- The left branch, for nodes before the center. -/
def numLeft (P Q : ℕ → ℕ) (i j : ℕ) : ℕ :=
  (Cn (i - 1) + Cn (j - 2)) * P (gapN j i) + 2 * (2716 - Cn i) * Q (gapN j i)

/-- An integer below `5432 · 2²⁰` times the ordinate before its last rounding. -/
def num (P Q : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if i < j then numRight P Q i j else if j < i then numLeft P Q i j
  else min (numLeft P Q i j) (numRight P Q i j)

theorem num_le (P Q : ℕ → ℕ)
    (hP : ∀ j k : ℕ, (P (gapN j k) : ℚ) / 2 ^ 20 ≤
      roundDown (s * g true ((j : ℚ) / 28 - (k : ℚ) / 28)))
    (hQ : ∀ j k : ℕ, (Q (gapN j k) : ℚ) / 2 ^ 20 ≤
      roundDown (s * g false ((j : ℚ) / 28 - (k : ℚ) / 28)))
    (i : Cell) (j : Node) :
    (num P Q i.val j.val : ℚ) ≤ 5432 * 2 ^ 20 * preOrdinate i j := by
  have hp := hP j.val i.val
  have hq := hQ j.val i.val
  rw [div_le_iff₀ (by positivity)] at hp hq
  have hCi := Cn_le i.val
  have hCj := Cn_le (j.val + 1)
  have hA : ((5432 - Cn i.val - Cn (j.val + 1) : ℕ) : ℚ) =
      5432 - (Cn i.val : ℚ) - (Cn (j.val + 1) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hA0 : (0 : ℚ) ≤ 5432 - (Cn i.val : ℚ) - (Cn (j.val + 1) : ℚ) := by
    rw [← hA]
    exact Nat.cast_nonneg _
  have hB : ((2716 - Cn i.val : ℕ) : ℚ) = 2716 - (Cn i.val : ℚ) := by
    rw [Nat.cast_sub hCi, Nat.cast_ofNat]
  have hB0 : (0 : ℚ) ≤ 2716 - (Cn i.val : ℚ) := by
    rw [← hB]
    exact Nat.cast_nonneg _
  have hR : (numRight P Q i.val j.val : ℚ) ≤ 5432 * 2 ^ 20 *
      ((1 - (cdf ((i.val : ℚ) / 28) + cdf (node j + 1 / 28)) / 2) *
          roundDown (s * g true (node j - (i.val : ℚ) / 28)) +
        cdf ((i.val : ℚ) / 28 - 1 / 28) *
          roundDown (s * g false (node j - (i.val : ℚ) / 28))) := by
    simp only [node, cdf_node, cdf_node_succ, cdf_node_pred, numRight]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hA]
    have h₁ := mul_le_mul_of_nonneg_left hp hA0
    have h₂ := mul_le_mul_of_nonneg_left hq
      (show (0 : ℚ) ≤ 2 * (Cn (i.val - 1) : ℚ) from
        mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
  have hL : (numLeft P Q i.val j.val : ℚ) ≤ 5432 * 2 ^ 20 *
      ((cdf ((i.val : ℚ) / 28 - 1 / 28) + cdf (node j - 2 / 28)) / 2 *
          roundDown (s * g true (node j - (i.val : ℚ) / 28)) +
        (1 - cdf ((i.val : ℚ) / 28)) *
          roundDown (s * g false (node j - (i.val : ℚ) / 28))) := by
    simp only [node, cdf_node, cdf_node_pred_two, cdf_node_pred, numLeft]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hB]
    have h₁ := mul_le_mul_of_nonneg_left hp
      (show (0 : ℚ) ≤ (Cn (i.val - 1) : ℚ) + (Cn (j.val - 2) : ℚ) from
        add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have h₂ := mul_le_mul_of_nonneg_left hq
      (show (0 : ℚ) ≤ 2 * (2716 - (Cn i.val : ℚ)) by linarith)
    push_cast
    linarith
  unfold preOrdinate num
  simp only []
  split_ifs with h₁ h₂
  · exact hR
  · exact hL
  · rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℚ) ≤ 5432 * 2 ^ 20), Nat.cast_min]
    exact le_min (le_trans (min_le_left _ _) hL) (le_trans (min_le_right _ _) hR)

end ErdosSwarm.Erdos530Gap428
