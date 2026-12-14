import ErdosSwarm

/-!
Fixture for `ErdosSwarm/Erdos406Small.lean`: powers of 2 with restricted base-3 digits, for
exponents up to `10000`. It restates the module's results, FC's two sets
(`FormalConjectures/ErdosProblems/406.lean:35` and `:43`) cut at `2 ^ 10000`, and a few
instances, and it pins the axioms.
-/

namespace Erdos406

/-- FC's `erdos_406` set, token for token, intersected with `[0, 2 ^ 10000]`. -/
example : { n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1] } ∩ Set.Iic (2 ^ 10000) = {1, 4, 256} :=
  ErdosSwarm.Erdos406Small.erdos_406_inter

/-- FC's `erdos_406.variants.one_two` statement, token for token, with the set cut at
`2 ^ 10000`. -/
example : IsGreatest ({ n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [1, 2] } ∩ Set.Iic (2 ^ 10000))
    (2 ^ 15) :=
  ErdosSwarm.Erdos406Small.erdos_406_one_two_inter

end Erdos406

namespace ErdosSwarm.Erdos406Small

example {k : ℕ} (hk : k ≤ 10000) :
    Nat.digits 3 (2 ^ k) ⊆ [0, 1] ↔ k = 0 ∨ k = 2 ∨ k = 8 :=
  digits_subset_zero_one_iff hk

example {k : ℕ} (hk : k ≤ 10000) :
    Nat.digits 3 (2 ^ k) ⊆ [1, 2] ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 15 :=
  digits_subset_one_two_iff hk

example : {n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [1, 2]} ∩ Set.Iic (2 ^ 10000) =
    {1, 2, 4, 8, 16, 2 ^ 15} :=
  one_two_inter

/-- The witnesses: `256 = 100111₃` and `2 ^ 15 = 32768 = 1122221122₃`. -/
example : Nat.digits 3 256 = [1, 1, 1, 0, 0, 1] ∧
    Nat.digits 3 (2 ^ 15) = [2, 2, 1, 1, 2, 2, 2, 2, 1, 1] := by norm_num

/-- Two instances: `2 ^ 9 = 200222₃` has a digit `2`, and `2 ^ 10000` has both a `0` and
a `2` among its base-3 digits. -/
example : ¬ Nat.digits 3 (2 ^ 9) ⊆ [0, 1] := by
  rw [digits_subset_zero_one_iff (by norm_num)]; omega

example : ¬ Nat.digits 3 (2 ^ 10000) ⊆ [0, 1] ∧ ¬ Nat.digits 3 (2 ^ 10000) ⊆ [1, 2] := by
  rw [digits_subset_zero_one_iff le_rfl, digits_subset_one_two_iff le_rfl]; omega

end ErdosSwarm.Erdos406Small

/--
info: 'ErdosSwarm.Erdos406Small.erdos_406_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos406Small.erdos_406_inter

/--
info: 'ErdosSwarm.Erdos406Small.erdos_406_one_two_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos406Small.erdos_406_one_two_inter
