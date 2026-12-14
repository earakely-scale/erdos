import ErdosSwarm

/-!
Fixture for `ErdosSwarm/Erdos398Small.lean`: Brocard's equation `n! + 1 = m²` for `n ≤ 2000`.
It restates the module's results, FC's set (`FormalConjectures/ErdosProblems/398.lean:39`) cut at
`2000`, and a few instances, and it pins the axioms.
-/

open Nat

namespace Erdos398

/-- FC's set `{n | ∃ m, n ! + 1 = m ^ 2}`, token for token, intersected with `[0, 2000]`. -/
example : {n | ∃ m, n ! + 1 = m ^ 2} ∩ Set.Iic 2000 = {4, 5, 7} :=
  ErdosSwarm.Erdos398Small.erdos_398_inter

end Erdos398

namespace ErdosSwarm.Erdos398Small

example (n : ℕ) (hN : n ≤ 2000) : (∃ m, n ! + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7 :=
  sq_iff_of_le n hN

example : qs = [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2083] := rfl

/-- The three solutions: `4! + 1 = 5²`, `5! + 1 = 11²`, `7! + 1 = 71²`. -/
example : 4 ! + 1 = 5 ^ 2 ∧ 5 ! + 1 = 11 ^ 2 ∧ 7 ! + 1 = 71 ^ 2 := by decide

/-- Two instances: `6! + 1 = 721` and `2000! + 1` are not squares. -/
example : ¬ ∃ m, 6 ! + 1 = m ^ 2 := by
  rw [sq_iff_of_le 6 (by norm_num)]; omega

example : ¬ ∃ m, 2000 ! + 1 = m ^ 2 := by
  rw [sq_iff_of_le 2000 le_rfl]; omega

end ErdosSwarm.Erdos398Small

/--
info: 'ErdosSwarm.Erdos398Small.sq_iff_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos398Small.sq_iff_of_le

/--
info: 'ErdosSwarm.Erdos398Small.erdos_398_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos398Small.erdos_398_inter
