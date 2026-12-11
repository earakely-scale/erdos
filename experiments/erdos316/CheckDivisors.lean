import ErdosSwarm

/-! # Checking the Erdős Problem 316 divisor sets (`ErdosSwarm.Erdos316Divisors`) -/

open Finset ErdosSwarm.Erdos316

/-- The main statement, restated literally and proved by the module theorem. -/
example (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, 0 < N ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ (∀ a ∈ A, a ∣ N) ∧
      ∑ k ∈ A, (1 / k : ℚ) = n - 1 / N :=
  exists_divisor_set n hn

/-- It applies at `n = 2` (Sándor's case) and at every larger `n`, e.g. `n = 5`. -/
example : ∃ N : ℕ, 0 < N ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧ (∀ a ∈ A, a ∣ N) ∧
    ∑ k ∈ A, (1 / k : ℚ) = 5 - 1 / N := by
  simpa using exists_divisor_set 5 (by norm_num)

/-- The hypothesis `1 ≤ n` is needed: at `n = 0` the right side `-1/N` is negative. -/
example : ¬ ∃ N : ℕ, 0 < N ∧ ∃ A : Finset ℕ, A.Nonempty ∧ 0 ∉ A ∧ 1 ∉ A ∧
    (∀ a ∈ A, a ∣ N) ∧ ∑ k ∈ A, (1 / k : ℚ) = (0 : ℕ) - 1 / N := by
  rintro ⟨N, hN, A, -, -, -, -, h⟩
  have h0 : 0 ≤ ∑ k ∈ A, (1 / k : ℚ) := sum_nonneg (fun _ _ => by positivity)
  have hpos : (0 : ℚ) < 1 / N := by positivity
  push_cast at h
  linarith

/- ## Instances of the shape the module produces -/

/-- `n = 1`: `N = 6`, `A = {2, 3}`, `1/2 + 1/3 = 1 - 1/6`. -/
example : (∀ a ∈ ({2, 3} : Finset ℕ), a ∣ 6) ∧
    ∑ k ∈ ({2, 3} : Finset ℕ), (1 / k : ℚ) = 1 - 1 / 6 := by
  refine ⟨by decide, ?_⟩
  simp [sum_insert, sum_singleton]
  norm_num

/-- `n = 2`: Sándor's set, the divisors of `120` other than `1` and `120`;
`∑ 1/k = 239/120 = 2 - 1/120`. -/
example : ((120 : ℕ).divisors.erase 1).erase 120 =
    {2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60} := by decide +kernel

example : ∑ k ∈ ({2, 3, 4, 5, 6, 8, 10, 12, 15, 20, 24, 30, 40, 60} : Finset ℕ), (1 / k : ℚ) =
    2 - 1 / 120 := by
  simp [sum_insert, sum_singleton]
  norm_num

/-- `exists_sum_divisors` at `n = 1`: `N = 12`, `D = {1, 4, 6}`, `1 + 4 + 6 + 1 = 12`. -/
example : (∀ d ∈ ({1, 4, 6} : Finset ℕ), d ∣ 12 ∧ d < 12) ∧
    ∑ d ∈ ({1, 4, 6} : Finset ℕ), d + 1 = 1 * 12 := by decide

/-- The construction's `T`: `945 = 3³·5·7` is odd, and its divisors other than `1` sum to
`1919 > 945`, so `exists_odd_abundant` at `n = 1` can take `m = 945`. -/
example : Odd 945 ∧ 1 * 945 < ∑ d ∈ (945 : ℕ).divisors.erase 1, d := by decide +kernel

example : ∑ d ∈ (945 : ℕ).divisors.erase 1, d = 1919 ∧ (945 : ℕ) < 1919 := by decide +kernel

/-- The module's statement at `n = 1` (all of `exists_odd_abundant`, `exists_sum_divisors`). -/
example : ∃ m : ℕ, Odd m ∧ 1 * m < ∑ d ∈ m.divisors.erase 1, d := exists_odd_abundant 1
example : ∃ N : ℕ, 2 ≤ N ∧ ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ N ∧ d < N) ∧
    ∑ d ∈ D, d + 1 = 3 * N := exists_sum_divisors 3 (by norm_num)

/-- `odd_mul_two_pow_inj`: `3·2² = 3·2²`, and `12 = 1·2² · 3` has odd part `3`, not `1`. -/
example : (3 = 3 ∧ 2 = 2) := odd_mul_two_pow_inj (e := 3) (e' := 3) (i := 2) (j := 2)
  (by decide) (by decide) rfl
example : ¬ ((3 : ℕ) * 2 ^ 2 = 1 * 2 ^ 3) := by decide

/-- The odd harmonic sums pass `2` by `K = 8`: `1 + 1/3 + ⋯ + 1/15 ≥ 2`. -/
example : (2 : ℚ) ≤ ∑ j ∈ range 8, (1 / (2 * j + 1) : ℚ) := by
  simp [sum_range_succ]
  norm_num

/-- ... but not by `K = 7`: `1 + 1/3 + ⋯ + 1/13 < 2`. -/
example : ∑ j ∈ range 7, (1 / (2 * j + 1) : ℚ) < 2 := by
  simp [sum_range_succ]
  norm_num

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos316.exists_divisor_set' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_divisor_set

/--
info: 'ErdosSwarm.Erdos316.exists_sum_divisors' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_sum_divisors

/--
info: 'ErdosSwarm.Erdos316.exists_odd_abundant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_odd_abundant

/--
info: 'ErdosSwarm.Erdos316.exists_odd_harmonic_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.exists_odd_harmonic_ge

/--
info: 'ErdosSwarm.Erdos316.odd_mul_two_pow_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos316.odd_mul_two_pow_inj
