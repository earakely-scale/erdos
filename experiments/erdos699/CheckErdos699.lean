import ErdosSwarm

/-! # Checking Erdős Problem 699, the Sylvester–Schur statement -/

/-- The FC statement, restated token for token, proved by the module theorem. -/
example (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i :=
  ErdosSwarm.Erdos699.sylvester_schur n i hi hi_half

/-- The same statement, proved by the Results export. -/
example (n i : ℕ) (hi : 1 ≤ i) (hi_half : i ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.choose n i :=
  ErdosSwarm.Results.erdos_699_sylvester_schur n i hi hi_half

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos699.sylvester_schur := ErdosSwarm.Erdos699.sylvester_schur
example : type_of% @_root_.Erdos699.sylvester_schur := ErdosSwarm.Results.erdos_699_sylvester_schur

/-- An instance: `C(10, 5) = 252 = 2² · 3² · 7`, and the prime `7 > 5` divides it. -/
example : Nat.choose 10 5 = 252 := by decide
example : ∃ p : ℕ, p.Prime ∧ 5 < p ∧ p ∣ Nat.choose 10 5 :=
  ErdosSwarm.Erdos699.sylvester_schur 10 5 (by decide) (by decide)
example : (7 : ℕ).Prime ∧ 5 < 7 ∧ 7 ∣ Nat.choose 10 5 := by
  refine ⟨by norm_num, by decide, by decide⟩

/-- The boundary case `n = 2i`: `C(2, 1) = 2` and `2 > 1`. -/
example : ∃ p : ℕ, p.Prime ∧ 1 < p ∧ p ∣ Nat.choose 2 1 :=
  ErdosSwarm.Erdos699.sylvester_schur 2 1 (by decide) (by decide)

/-- The hypothesis `i ≤ n / 2` is needed: `C(4, 3) = 4` has no prime factor `> 3`. -/
example : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ Nat.choose 4 3 := by
  rintro ⟨p, hp, hlt, hd⟩
  have h4 : Nat.choose 4 3 = 4 := by decide
  rw [h4] at hd
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hd
  interval_cases p
  norm_num at hp

/-- The hypothesis `1 ≤ i` is needed: `C(n, 0) = 1` has no prime factor. -/
example (n : ℕ) : ¬ ∃ p : ℕ, p.Prime ∧ 0 < p ∧ p ∣ Nat.choose n 0 := by
  rintro ⟨p, hp, -, hd⟩
  rw [Nat.choose_zero_right, Nat.dvd_one] at hd
  exact hp.ne_one hd

/-- info: 'ErdosSwarm.Erdos699.sylvester_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos699.sylvester_schur

/-- info: 'ErdosSwarm.Results.erdos_699_sylvester_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_699_sylvester_schur

/-- info: 'ErdosSwarm.Erdos961.sylvester_schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos961.sylvester_schur
