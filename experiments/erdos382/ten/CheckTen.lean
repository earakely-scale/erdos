import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Ten`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/ten/CheckTen.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 10` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 10 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Ten.erdos_382_parts_ii_le_10

-- The witness pair, with `v - u = 10`.
example : LargestPrimeRepeated 40533366231 40533366241 ∧ 40533366241 - 40533366231 = 10 :=
  ⟨ErdosSwarm.Erdos382Ten.largestPrimeRepeated_40533366231, rfl⟩

/-- info: 'ErdosSwarm.Erdos382Ten.erdos_382_parts_ii_le_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Ten.erdos_382_parts_ii_le_10

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

end Erdos382
