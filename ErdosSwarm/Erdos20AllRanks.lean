import ErdosSwarm.Erdos20Inflation

/-!
# A quantitative lower bound at every positive rank

At rank three times q, pentagon substitution multiplies the family size
by 10^q. Append rank one or two by products. The squared cost of this
last step relative to the exponential scale is at most 25/9, below the
factor of three in the rank. This argument concerns lower bounds only.
-/

namespace ErdosSwarm.Erdos20

open _root_.Erdos20 (f)

private theorem append_remainder {q r : ℕ} (hq : 1 ≤ q) (hr : r < 3) :
    ∃ a : ℕ, 10 ^ r ≤ 3 * a ^ 2 ∧
      (f q 3 - 1) * 10 ^ q * a ≤ f (3 * q + r) 3 - 1 := by
  have h := pentagon_inflate hq
  rcases Nat.eq_zero_or_pos r with rfl | hpos
  · exact ⟨1, by decide, by simpa using h⟩
  refine ⟨f r 3 - 1, ?_, (Nat.mul_le_mul_right _ h).trans
    (pred_f_mul_le_pred_f_add (by omega) hpos (by decide))⟩
  interval_cases r
  · rw [f_one (by decide : 2 ≤ 3)]
    decide
  · rw [f_two_three]
    decide

/-- The largest free family has size at least the square root of 2·10^n / (5n).
The coefficient is sharp for this form of the bound since n = 1 gives equality. -/
theorem twice_ten_pow_le_five_mul_rank_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    2 * 10 ^ n ≤ 5 * n * (f n 3 - 1) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 3
    · interval_cases n
      · rw [f_one (by decide : 2 ≤ 3)]
        decide
      · rw [f_two_three]
        decide
    let q := n / 3
    let r := n % 3
    have hq : 1 ≤ q := by omega
    have eq : 3 * q + r = n := Nat.div_add_mod n 3
    obtain ⟨a, ha, h⟩ := append_remainder hq (show r < 3 by omega)
    rw [eq] at h
    calc
      2 * 10 ^ n = (2 * 10 ^ q) * (10 ^ q) ^ 2 * 10 ^ r := by
        rw [← pow_mul, mul_assoc 2, mul_assoc 2, ← pow_add, ← pow_add,
          show q + q * 2 + r = n by omega]
      _ ≤ (5 * q * (f q 3 - 1) ^ 2) * (10 ^ q) ^ 2 * (3 * a ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (ih q (by omega) hq)) ha
      _ = 5 * (3 * q) * ((f q 3 - 1) * 10 ^ q * a) ^ 2 := by ring
      _ ≤ 5 * n * (f n 3 - 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 5 (by omega)) (Nat.pow_le_pow_left h _)

end ErdosSwarm.Erdos20
