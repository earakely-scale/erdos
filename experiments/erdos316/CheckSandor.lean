import ErdosSwarm

/-! # Checks for Sándor's generalized counterexample in Erdős problem 316 -/

open ErdosSwarm.Results

example : type_of% @_root_.Erdos316.erdos_316.variants.generalized :=
  erdos_316_variants_generalized

example (n : ℕ) (hn : 2 ≤ n) : ∃ A : Finset ℕ,
    A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ ∑ k ∈ A, (1 / k : ℚ) < n ∧ ∀ P : Finpartition A,
    P.parts.card ≤ n → ∃ p ∈ P.parts, 1 ≤ ∑ n ∈ p, (1 / n : ℚ) :=
  erdos_316_variants_generalized n hn

example : ∃ A : Finset ℕ,
    A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ ∑ k ∈ A, (1 / k : ℚ) < 3 ∧ ∀ P : Finpartition A,
    P.parts.card ≤ 3 → ∃ p ∈ P.parts, 1 ≤ ∑ n ∈ p, (1 / n : ℚ) :=
  erdos_316_variants_generalized 3 (by decide)

-- At n = 1 the partition with a single part has the same sum as the whole set.
example : ¬ ∃ A : Finset ℕ,
    A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ ∑ k ∈ A, (1 / k : ℚ) < 1 ∧ ∀ P : Finpartition A,
    P.parts.card ≤ 1 → ∃ p ∈ P.parts, 1 ≤ ∑ n ∈ p, (1 / n : ℚ) := by
  rintro ⟨A, hA, _, _, hsum, hparts⟩
  obtain ⟨p, hp, hge⟩ := hparts (Finpartition.indiscrete hA.ne_empty) (by simp)
  rw [Finpartition.indiscrete_parts, Finset.mem_singleton] at hp
  exact hsum.not_ge (hp ▸ hge)

/--
info: 'ErdosSwarm.Erdos316.generalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.generalized

/--
info: 'ErdosSwarm.Results.erdos_316_variants_generalized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_316_variants_generalized
