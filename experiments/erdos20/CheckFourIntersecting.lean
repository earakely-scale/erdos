import ErdosSwarm

/-! Intersecting four-sets and the two counts at maximum overlap degree. -/

open Finset ErdosSwarm.Erdos20 ErdosSwarm.Erdos20.FreeThree

example {α : Type} [DecidableEq α] {T : Finset (Finset α)}
    (h : FreeThree T 4) (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q)
    (h₃ : _root_.Erdos20.f 3 3 ≤ 21) : T.card ≤ 49 :=
  h.intersecting_four_le hi h₃

-- The assumption holds by the exact value f 3 3 = 21.
example {α : Type} [DecidableEq α] {T : Finset (Finset α)}
    (h : FreeThree T 4) (hi : ∀ P ∈ T, ∀ Q ∈ T, ¬ Disjoint P Q) : T.card ≤ 49 :=
  h.intersecting_four_le hi f_three_three_eq.le

example : 39 ≤ (49 : ℕ) ∧ 47 ≤ 47 := four_arithmetic 0
example : 46 ≤ (51 : ℕ) ∧ 51 ≤ 51 := four_arithmetic 1
example : 53 ≤ (53 : ℕ) ∧ 55 ≤ 55 := four_arithmetic 2
example : 55 ≤ (57 : ℕ) ∧ 57 ≤ 63 := four_arithmetic 4

#print axioms ErdosSwarm.Erdos20.FreeThree.four_arithmetic
#print axioms ErdosSwarm.Erdos20.FreeThree.intersecting_four_le
