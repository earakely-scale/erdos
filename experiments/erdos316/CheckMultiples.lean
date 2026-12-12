import ErdosSwarm

/-! # Checks for Sándor's sets with prescribed denominators in Erdős problem 316 -/

open ErdosSwarm.Erdos316

/-- The all-parameter witness, restated. -/
example : ∀ n D K : ℕ, 1 ≤ n → 1 ≤ D →
    ∃ M : ℕ, 0 < M ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
      (∀ a ∈ A, a ∣ M ∧ D ∣ a ∧ K < a) ∧ ∑ a ∈ A, (1 / a : ℚ) = n - 1 / M :=
  exists_divisor_set_dvd_gt

/-- The partition corollary, restated. -/
example : ∀ n D K : ℕ, 2 ≤ n → 1 ≤ D →
    ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ (∀ a ∈ A, D ∣ a ∧ K < a) ∧
      ∑ k ∈ A, (1 / k : ℚ) < n ∧ ∀ P : Finpartition A,
      P.parts.card ≤ n → ∃ p ∈ P.parts, 1 ≤ ∑ k ∈ p, (1 / k : ℚ) :=
  exists_counterexample_dvd_gt

/-- The witness at `n = 3`, `D = 6`, `K = 100`. -/
example : ∃ M : ℕ, 0 < M ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
    (∀ a ∈ A, a ∣ M ∧ 6 ∣ a ∧ 100 < a) ∧ ∑ a ∈ A, (1 / a : ℚ) = 3 - 1 / M :=
  exists_divisor_set_dvd_gt 3 6 100 (by norm_num) (by norm_num)

/-- The counterexample at `n = 3`, `D = 6`, `K = 100`. -/
example : ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ (∀ a ∈ A, 6 ∣ a ∧ 100 < a) ∧
    ∑ k ∈ A, (1 / k : ℚ) < 3 ∧ ∀ P : Finpartition A,
    P.parts.card ≤ 3 → ∃ p ∈ P.parts, 1 ≤ ∑ k ∈ p, (1 / k : ℚ) :=
  exists_counterexample_dvd_gt 3 6 100 (by norm_num) (by norm_num)

/-- Dropping the support conditions gives the FC body of `erdos_316.variants.generalized`
(316.lean:85-87, verbatim) at `n = 3`. -/
example : ∀ n : ℕ, n = 3 → ∃ A : Finset ℕ,
    A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ ∑ k ∈ A, (1 / k : ℚ) < n ∧ ∀ P : Finpartition A,
    P.parts.card ≤ n → ∃ p ∈ P.parts, 1 ≤ ∑ n ∈ p, (1 / n : ℚ) := by
  rintro n rfl
  obtain ⟨A, hne, h0, h1, -, hlt, hP⟩ := exists_counterexample_dvd_gt 3 6 100 (by norm_num) (by norm_num)
  exact ⟨A, hne, h0, h1, hlt, hP⟩

/--
info: 'ErdosSwarm.Erdos316.exists_divisor_set_dvd_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_divisor_set_dvd_gt

/--
info: 'ErdosSwarm.Erdos316.exists_counterexample_dvd_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_counterexample_dvd_gt
