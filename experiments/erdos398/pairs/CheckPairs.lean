import ErdosSwarm

/-! Check the public classification of Brocard pairs and its largest witness. -/

open Nat in
example {n m : ℕ} (hN : n ≤ 2000) :
    n ! + 1 = m ^ 2 ↔ (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  ErdosSwarm.Erdos398Pairs.factorial_add_one_eq_sq_iff hN

example : Nat.factorial 7 + 1 = 71 ^ 2 := by decide
