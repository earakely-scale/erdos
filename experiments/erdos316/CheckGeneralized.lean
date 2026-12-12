import ErdosSwarm

/-! # Checks for Sándor's two-part example in Erdős problem 316 -/

open ErdosSwarm.Erdos316

example : ∀ n : ℕ, n = 2 → ∃ A : Finset ℕ,
    A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ ∑ k ∈ A, (1 / k : ℚ) < n ∧ ∀ P : Finpartition A,
    P.parts.card ≤ n → ∃ p ∈ P.parts, 1 ≤ ∑ n ∈ p, (1 / n : ℚ) := by
  rintro n rfl
  exact generalized_two

example : ∑ k ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60} : Finset ℕ),
    (1 / k : ℚ) = 239 / 120 := by decide +kernel

/--
info: 'ErdosSwarm.Erdos316.exists_part_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_part_one_le

/--
info: 'ErdosSwarm.Erdos316.generalized_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.generalized_two
