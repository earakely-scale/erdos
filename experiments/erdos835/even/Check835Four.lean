import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos835.Four`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos835/even/Check835Four.lean`

FC `835.lean`, line 80 (`johnsonGraph_2k_k_chromaticNumber_known_cases`), restated token for
token and checked against `type_of%` by `rfl`; the case `k = 4` (`four`) and the reduction of the
FC statement to `k = 6, 8` (`of_six_eight`); sharpness (`chromaticNumber_eq`); the CNF's shape; and the axioms, pinned.
-/

open Finset SimpleGraph

namespace Erdos835

set_option linter.unusedVariables false in
example : (type_of% @Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases) =
    ∀ (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8), J(2 * k, k).chromaticNumber > k + 1 := rfl

-- The case `k = 4` of the FC statement.
example : J(2 * 4, 4).chromaticNumber > 4 + 1 := ErdosSwarm.Erdos835.Four.four

-- Sharpness: `χ(J(8, 4)) = 6`.
example : J(2 * 4, 4).chromaticNumber = 6 := ErdosSwarm.Erdos835.Four.chromaticNumber_eq

-- The FC statement, given its cases `k = 6` and `k = 8`.
example (h6 : J(2 * 6, 6).chromaticNumber > 6 + 1) (h8 : J(2 * 8, 8).chromaticNumber > 8 + 1) :
    type_of% @Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases :=
  ErdosSwarm.Erdos835.Four.of_six_eight h6 h8

end Erdos835

namespace ErdosSwarm.Erdos835.Four

-- `F84`: `70` "some colour" clauses and `5 · 560` edge clauses (`J(8, 4)` is `16`-regular, so
-- it has `70 · 16 / 2 = 560` edges), as in the header `p cnf 350 2870` of `j84.cnf`.
example : aloClauses.length = 70 ∧ edgeClauses.length = 2800 ∧ F84.length = 2870 := by
  decide +kernel

-- The first clause of each kind: vertex `{0, 1, 2, 3}` has some colour, and its neighbour
-- `{0, 1, 2, 4}` doesn't share colour `0` with it.
example : aloClauses.head? = some [.pos 0, .pos 1, .pos 2, .pos 3, .pos 4] := rfl

example : edgeClauses.head?.map (listBeq litBeq [.neg 0, .neg 5]) = some true := by decide +kernel

-- The vertices are the `70` distinct `4`-subsets of `Fin 8`.
example : verts.length = 70 ∧ verts.Nodup ∧ (verts.map List.toFinset).Nodup := by decide +kernel

/-- info: 'ErdosSwarm.Erdos835.Four.four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms four

/-- info: 'ErdosSwarm.Erdos835.Four.chromaticNumber_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chromaticNumber_eq

/-- info: 'ErdosSwarm.Erdos835.Four.of_six_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms of_six_eight

/-- info: 'ErdosSwarm.Erdos835.Four.F84_unsat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms F84_unsat

end ErdosSwarm.Erdos835.Four
