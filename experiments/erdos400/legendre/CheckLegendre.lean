import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos400.sum_le_add_digits`

Restates the theorem token for token, applies it to `a = ![3, 3]` and `a = ![4, 3]` at `n = 6`
(`3! · 3! = 36 ∣ 720` and `4! · 3! = 144 ∣ 720`), and checks its axioms.
-/

open Nat

/-- The statement from the task, token for token. -/
example {k n : ℕ} (a : Fin k → ℕ) (h : (∏ i, (a i)!) ∣ n !) :
    ∑ i, a i ≤ n + ∑ i, (Nat.digits 2 (a i)).sum :=
  ErdosSwarm.Erdos400.sum_le_add_digits a h

/-- `a = ![3, 3]`, `n = 6`: `36 ∣ 720`. -/
example : ∑ i, (![3, 3] : Fin 2 → ℕ) i ≤ 6 + ∑ i, (Nat.digits 2 ((![3, 3] : Fin 2 → ℕ) i)).sum :=
  ErdosSwarm.Erdos400.sum_le_add_digits _ (by decide)

/-- `a = ![4, 3]`, `n = 6`: `144 ∣ 720`. -/
example : ∑ i, (![4, 3] : Fin 2 → ℕ) i ≤ 6 + ∑ i, (Nat.digits 2 ((![4, 3] : Fin 2 → ℕ) i)).sum :=
  ErdosSwarm.Erdos400.sum_le_add_digits _ (by decide)

/-- The binary digit sums in these instances: `s₂(3) = 2`, `s₂(4) = 1`. -/
example : (Nat.digits 2 3).sum = 2 ∧ (Nat.digits 2 4).sum = 1 := by norm_num

/-- Legendre's formula at `p = 2` at `m = 6`: `v₂(720) + s₂(6) = 4 + 2 = 6`. -/
example : padicValNat 2 6 ! + (Nat.digits 2 6).sum = 6 :=
  ErdosSwarm.Erdos400.padicValNat_two_factorial_add_digits 6

/--
info: 'ErdosSwarm.Erdos400.sum_le_add_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos400.sum_le_add_digits
