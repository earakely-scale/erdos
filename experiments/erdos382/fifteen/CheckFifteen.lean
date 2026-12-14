import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Fifteen`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/fifteen/CheckFifteen.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 15` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 15 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Fifteen.erdos_382_parts_ii_le_15

-- The witness pair, with `v - u = 15`.
example :
    LargestPrimeRepeated 52629641927627 52629641927642 ∧ 52629641927642 - 52629641927627 = 15 :=
  ⟨ErdosSwarm.Erdos382Fifteen.largestPrimeRepeated_52629641927627, rfl⟩

-- The case `k = 15` itself.
example : ∃ u v : ℕ, LargestPrimeRepeated u v ∧ 15 ≤ v - u :=
  ErdosSwarm.Erdos382Fifteen.erdos_382_parts_ii_le_15 15 le_rfl

/-- info: 'ErdosSwarm.Erdos382Fifteen.erdos_382_parts_ii_le_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Fifteen.erdos_382_parts_ii_le_15

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

end Erdos382
