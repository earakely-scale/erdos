import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Small`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/small/CheckSmall.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 7` and with `k ≤ 8` added. The restated body is checked against
`type_of% Erdos382.erdos_382.parts.ii` by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 7 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Small.erdos_382_parts_ii_le_7

example :
    ∀ k : ℕ, k ≤ 8 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Small.erdos_382_parts_ii_le_8

-- The witness pairs, with `v - u = 7` and `v - u = 8`.
example : LargestPrimeRepeated 4541154 4541161 ∧ 4541161 - 4541154 = 7 :=
  ⟨ErdosSwarm.Erdos382Small.largestPrimeRepeated_4541154, rfl⟩

example : LargestPrimeRepeated 75047565 75047573 ∧ 75047573 - 75047565 = 8 :=
  ⟨ErdosSwarm.Erdos382Small.largestPrimeRepeated_75047565, rfl⟩

/-- info: 'ErdosSwarm.Erdos382Small.erdos_382_parts_ii_le_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Small.erdos_382_parts_ii_le_7

/-- info: 'ErdosSwarm.Erdos382Small.erdos_382_parts_ii_le_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Small.erdos_382_parts_ii_le_8

end Erdos382
