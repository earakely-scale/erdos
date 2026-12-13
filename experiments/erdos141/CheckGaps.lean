import ErdosSwarm

/-! # The shared prime-index lemma for Erdős Problem 141 and its axiom dependencies -/

open Erdos141 ErdosSwarm.Erdos141Gaps

/-- The registered statement, restated verbatim. -/
example {p d L : ℕ} (hd : 0 < d) (hp : ∀ j < L, (p + d * j).Prime)
    (hgap : ∀ j k : ℕ, j + 1 < L → k < d - 1 → ¬ (p + d * j + 1 + k).Prime)
    (j : ℕ) (hj : j < L) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + j) = p + d * j :=
  nth_prime_of_gaps hd hp hgap j hj

/-- `2, 3`: step `d = 1`, so every gap is empty and the gap hypothesis is vacuous. -/
example (j : ℕ) (hj : j < 2) : Nat.nth Nat.Prime (Nat.count Nat.Prime 2 + j) = 2 + 1 * j :=
  nth_prime_of_gaps (p := 2) (d := 1) (L := 2) Nat.one_pos
    (fun j hj => by interval_cases j <;> norm_num)
    (fun _ k _ hk => absurd hk (Nat.not_lt_zero k)) j hj

/-- `3, 5, 7`: step `d = 2`, and the gaps `{4}` and `{6}` contain no prime. -/
example (j : ℕ) (hj : j < 3) : Nat.nth Nat.Prime (Nat.count Nat.Prime 3 + j) = 3 + 2 * j :=
  nth_prime_of_gaps (p := 3) (d := 2) (L := 3) Nat.two_pos
    (fun j hj => by interval_cases j <;> norm_num)
    (fun j k hj hk => by
      have hj2 : j < 2 := by omega
      interval_cases j <;> interval_cases k <;> norm_num) j hj

/-- With the prime counts below 2 and 3 evaluated, the specializations give the
zero-based indices: 2 and 3 are primes 0 and 1, and 3, 5, 7 are primes 1, 2 and 3. -/
example : Nat.nth Nat.Prime 0 = 2 ∧ Nat.nth Nat.Prime 1 = 3 ∧ Nat.nth Nat.Prime 2 = 5 ∧
    Nat.nth Nat.Prime 3 = 7 := by
  have h2 : Nat.count Nat.Prime 2 = 0 := by
    simp only [Nat.count_eq_card_filter_range]
    decide +kernel
  have h3 : Nat.count Nat.Prime 3 = 1 := by
    simp only [Nat.count_eq_card_filter_range]
    decide +kernel
  have hp2 : ∀ j < 2, (2 + 1 * j).Prime := fun j hj => by interval_cases j <;> norm_num
  have hp3 : ∀ j < 3, (3 + 2 * j).Prime := fun j hj => by interval_cases j <;> norm_num
  have g2 : ∀ j k : ℕ, j + 1 < 2 → k < 1 - 1 → ¬ (2 + 1 * j + 1 + k).Prime :=
    fun _ k _ hk => absurd hk (Nat.not_lt_zero k)
  have g3 : ∀ j k : ℕ, j + 1 < 3 → k < 2 - 1 → ¬ (3 + 2 * j + 1 + k).Prime :=
    fun j k hj hk => by
      have hj2 : j < 2 := by omega
      interval_cases j <;> interval_cases k <;> norm_num
  have a := nth_prime_of_gaps Nat.one_pos hp2 g2 0 (by norm_num)
  have b := nth_prime_of_gaps Nat.two_pos hp3 g3 0 (by norm_num)
  have c := nth_prime_of_gaps Nat.two_pos hp3 g3 1 (by norm_num)
  have e := nth_prime_of_gaps Nat.two_pos hp3 g3 2 (by norm_num)
  rw [h2] at a
  rw [h3] at b c e
  exact ⟨a, b, c, e⟩

/-- The length-five and length-six witnesses, which now use the shared lemma, still compile. -/
example : ∀ k, 5 ≤ k → k ≤ 6 → ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  intro k h5 h6
  obtain rfl | rfl : k = 5 ∨ k = 6 := by omega
  · exact ErdosSwarm.Erdos141Five.exists_five
  · exact ErdosSwarm.Erdos141Six.exists_six

/--
info: 'ErdosSwarm.Erdos141Gaps.nth_prime_of_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Gaps.nth_prime_of_gaps

/--
info: 'ErdosSwarm.Erdos141Gaps.count_after_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Gaps.count_after_gap

/--
info: 'ErdosSwarm.Erdos141Five.five_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Five.five_consecutive

/--
info: 'ErdosSwarm.Erdos141Six.six_consecutive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos141Six.six_consecutive
