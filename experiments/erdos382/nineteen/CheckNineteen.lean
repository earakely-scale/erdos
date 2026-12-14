import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Nineteen`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/nineteen/CheckNineteen.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 19` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 19 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Nineteen.erdos_382_parts_ii_le_19

-- The witness pair, with `v - u = 19`.
example :
    LargestPrimeRepeated 9413433889652568153 9413433889652568172 ∧ 9413433889652568172 - 9413433889652568153 = 19 :=
  ⟨ErdosSwarm.Erdos382Nineteen.largestPrimeRepeated_9413433889652568153, rfl⟩

-- The case `k = 19` itself.
example : ∃ u v : ℕ, LargestPrimeRepeated u v ∧ 19 ≤ v - u :=
  ErdosSwarm.Erdos382Nineteen.erdos_382_parts_ii_le_19 19 le_rfl

/-- info: 'ErdosSwarm.Erdos382Nineteen.erdos_382_parts_ii_le_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nineteen.erdos_382_parts_ii_le_19

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

-- The Pratt-certified prime and the square in the window.
example : Nat.Prime 3068131987 ∧ 3068131987 ^ 2 = 9413433889652568169 :=
  ⟨ErdosSwarm.Erdos382Nineteen.prime_3068131987, by norm_num⟩

/-- info: 'ErdosSwarm.Erdos382Nineteen.prime_3068131987' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nineteen.prime_3068131987

end Erdos382
