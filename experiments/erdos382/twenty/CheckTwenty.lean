import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Twenty`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/twenty/CheckTwenty.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 20` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 20 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Twenty.erdos_382_parts_ii_le_20

-- The witness pair, with `v - u = 20`.
example :
    LargestPrimeRepeated 14083836969988510181 14083836969988510201 ∧ 14083836969988510201 - 14083836969988510181 = 20 :=
  ⟨ErdosSwarm.Erdos382Twenty.largestPrimeRepeated_14083836969988510181, rfl⟩

-- The case `k = 20` itself.
example : ∃ u v : ℕ, LargestPrimeRepeated u v ∧ 20 ≤ v - u :=
  ErdosSwarm.Erdos382Twenty.erdos_382_parts_ii_le_20 20 le_rfl

/-- info: 'ErdosSwarm.Erdos382Twenty.erdos_382_parts_ii_le_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Twenty.erdos_382_parts_ii_le_20

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

-- The Pratt-certified prime and the square at the right end of the window.
example : Nat.Prime 3752843851 ∧ 3752843851 ^ 2 = 14083836969988510201 :=
  ⟨ErdosSwarm.Erdos382Twenty.prime_3752843851, by norm_num⟩

/-- info: 'ErdosSwarm.Erdos382Twenty.prime_3752843851' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Twenty.prime_3752843851

end Erdos382
