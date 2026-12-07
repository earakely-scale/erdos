import ErdosSwarm

/-! Checks for exponential bounds at arbitrarily large sunflower ranks. -/

namespace CheckAmplification

open Filter ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example {k C : ℕ} (hk : 2 ≤ k) (hC : 1 ≤ C) :
    (∃ᶠ n : ℕ in atTop, f n k ≤ C ^ n + 1) ↔ ∀ n ≥ 1, f n k ≤ C ^ n + 1 :=
  frequently_f_le_pow_add_one_iff hk hC

example : (type_of% @_root_.Erdos20.erdos_20) ↔
    ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ ∃ᶠ n : ℕ in atTop, f n k ≤ C ^ n + 1 :=
  erdos_20_iff_frequently_f_le_pow_add_one

-- With d = 3 and C = 2, the explicit cutoff is 3 * (2 ^ 3) ^ 2 = 192.
private theorem three_petals {n : ℕ} (hn : 192 ≤ n) : 2 ^ n + 1 < f n 3 :=
  pow_add_one_lt_f_of_rank (by decide) (by decide) (by decide : 1 ≤ 3)
    ((by decide : 2 ^ 3 + 1 ≤ 20).trans_lt twenty_lt_f_three_three) hn

example : ∀ᶠ n : ℕ in atTop, 2 ^ n + 1 < f n 3 :=
  eventually_atTop.2 ⟨192, fun _ => three_petals⟩

-- The two-petal bound follows in every positive rank from the accepted link recurrence.
private theorem two_petals : ∀ n ≥ 1, f n 2 ≤ 1 ^ n + 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [f_one (by decide : 2 ≤ 2)]
  | succ n hn ih =>
    simp only [one_pow] at ih ⊢
    have hsmall : f n 2 - 1 ≤ 1 := by omega
    have hstep : f (n + 1) 2 - 1 ≤ 1 := calc
      f (n + 1) 2 - 1 ≤ (n + 1) * (f n 2 - 1) - n := by
        simpa using pred_f_succ_le (k := 2) hn (by decide)
      _ ≤ (n + 1) * 1 - n := Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hsmall) _
      _ = 1 := by simp
    omega

example : ∃ᶠ n : ℕ in atTop, f n 2 ≤ 1 ^ n + 1 :=
  (frequently_f_le_pow_add_one_iff (by decide) (by decide)).2 two_petals

#print axioms pow_add_one_lt_f_of_rank
#print axioms frequently_f_le_pow_add_one_iff
#print axioms erdos_20_iff_frequently_f_le_pow_add_one

end CheckAmplification
