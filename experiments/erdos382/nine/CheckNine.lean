import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Nine`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/nine/CheckNine.lean`

FC `382.lean`, line 117 (`erdos_382.parts.ii`), restated token for token, and then with
`k ≤ 9` added. The restated body is checked against `type_of% Erdos382.erdos_382.parts.ii`
by `rfl`, and the axioms are pinned.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.parts.ii) =
    ∀ k : ℕ, ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u := rfl

example :
    ∀ k : ℕ, k ≤ 9 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  ErdosSwarm.Erdos382Nine.erdos_382_parts_ii_le_9

-- The witness pair, with `v - u = 9`.
example : LargestPrimeRepeated 4928180396 4928180405 ∧ 4928180405 - 4928180396 = 9 :=
  ⟨ErdosSwarm.Erdos382Nine.largestPrimeRepeated_4928180396, rfl⟩

-- The certificate lemma on FC's own test pair `(48, 50)`: `48 · 49 · 50 = 2⁵ · 3 · 5² · 7²`.
example : LargestPrimeRepeated 48 50 := by
  refine ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert (p := 7) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ⟨49, by simp, by norm_num⟩ ?_
  intro m hm q hq hqm
  have hl : ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 7 := by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
    interval_cases m
    · exact ⟨[2, 2, 2, 2, 3], by decide⟩
    · exact ⟨[7, 7], by decide⟩
    · exact ⟨[2, 5, 5], by decide⟩
  obtain ⟨l, hl, hlB⟩ := hl
  exact ErdosSwarm.Erdos382Nine.le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- info: 'ErdosSwarm.Erdos382Nine.erdos_382_parts_ii_le_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.erdos_382_parts_ii_le_9

/-- info: 'ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Nine.largestPrimeRepeated_of_cert

end Erdos382
