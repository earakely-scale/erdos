import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Seventeen`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/seventeen/CheckSeventeen.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 17` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 17 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Seventeen.erdos_382_parts_ii_le_17

-- The witness pair, with `v - u = 17`.
example :
    LargestPrimeRepeated 12339873448110272 12339873448110289 ∧ 12339873448110289 - 12339873448110272 = 17 :=
  ⟨ErdosSwarm.Erdos382Seventeen.largestPrimeRepeated_12339873448110272, rfl⟩

-- The case `k = 17` itself.
example : ∃ u v : ℕ, LargestPrimeRepeated u v ∧ 17 ≤ v - u :=
  ErdosSwarm.Erdos382Seventeen.erdos_382_parts_ii_le_17 17 le_rfl

/-- info: 'ErdosSwarm.Erdos382Seventeen.erdos_382_parts_ii_le_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Seventeen.erdos_382_parts_ii_le_17

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

end Erdos382
