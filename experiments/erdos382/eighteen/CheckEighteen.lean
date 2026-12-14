import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Eighteen`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/eighteen/CheckEighteen.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 18` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 18 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Eighteen.erdos_382_parts_ii_le_18

-- The witness pair, with `v - u = 18`.
example :
    LargestPrimeRepeated 4347828757731537944 4347828757731537962 ∧ 4347828757731537962 - 4347828757731537944 = 18 :=
  ⟨ErdosSwarm.Erdos382Eighteen.largestPrimeRepeated_4347828757731537944, rfl⟩

-- The case `k = 18` itself.
example : ∃ u v : ℕ, LargestPrimeRepeated u v ∧ 18 ≤ v - u :=
  ErdosSwarm.Erdos382Eighteen.erdos_382_parts_ii_le_18 18 le_rfl

/-- info: 'ErdosSwarm.Erdos382Eighteen.erdos_382_parts_ii_le_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Eighteen.erdos_382_parts_ii_le_18

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

-- The Pratt-certified prime and the square in the window.
example : Nat.Prime 2085144781 ∧ 2085144781 ^ 2 = 4347828757731537961 :=
  ⟨ErdosSwarm.Erdos382Eighteen.prime_2085144781, by norm_num⟩

/-- info: 'ErdosSwarm.Erdos382Eighteen.prime_2085144781' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Eighteen.prime_2085144781

end Erdos382
