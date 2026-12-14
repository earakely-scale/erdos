import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Eleven`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/eleven/CheckEleven.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 11` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 11 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Eleven.erdos_382_parts_ii_le_11

-- The witness pair, with `v - u = 11`.
example : LargestPrimeRepeated 111460496439 111460496450 ∧ 111460496450 - 111460496439 = 11 :=
  ⟨ErdosSwarm.Erdos382Eleven.largestPrimeRepeated_111460496439, rfl⟩

/-- info: 'ErdosSwarm.Erdos382Eleven.erdos_382_parts_ii_le_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Eleven.erdos_382_parts_ii_le_11

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

end Erdos382
