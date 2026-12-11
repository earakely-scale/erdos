import ErdosSwarm

/-! # Checking Erdős Problem 403 (Frankl, Lin) -/

open ErdosSwarm.Erdos403

/-- The FC statement, restated token for token, proved by the module theorem. -/
example :
    {p : ℕ × Finset ℕ | (∀ a ∈ p.2, 0 < a) ∧
      2 ^ p.1 = ∑ a ∈ p.2, a.factorial}.Finite :=
  ErdosSwarm.Erdos403.erdos_403

/-- The same literal statement, proved by the Results export. -/
example :
    {p : ℕ × Finset ℕ | (∀ a ∈ p.2, 0 < a) ∧
      2 ^ p.1 = ∑ a ∈ p.2, a.factorial}.Finite :=
  ErdosSwarm.Results.erdos_403

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos403.erdos_403 := ErdosSwarm.Erdos403.erdos_403
example : type_of% @_root_.Erdos403.erdos_403 := ErdosSwarm.Results.erdos_403

/-- The five known solutions satisfy the equation: `2^0 = 1!`, `2^1 = 2!`, `2^3 = 2! + 3!`,
`2^5 = 2! + 3! + 4!` and `2^7 = 2! + 3! + 5!`. -/
example : 2 ^ 0 = ∑ a ∈ ({1} : Finset ℕ), a.factorial := by decide
example : 2 ^ 1 = ∑ a ∈ ({2} : Finset ℕ), a.factorial := by decide
example : 2 ^ 3 = ∑ a ∈ ({2, 3} : Finset ℕ), a.factorial := by decide
example : 2 ^ 5 = ∑ a ∈ ({2, 3, 4} : Finset ℕ), a.factorial := by decide
example : 2 ^ 7 = ∑ a ∈ ({2, 3, 5} : Finset ℕ), a.factorial := by decide

/-- The bounds apply to the largest solution: `7 < 255` and `{2, 3, 5} ⊆ range 60`. -/
example : 7 < 255 := exp_lt (A := {2, 3, 5}) (by decide) (by decide)
example : ({2, 3, 5} : Finset ℕ) ⊆ Finset.range 60 :=
  subset_range (m := 7) (by decide) (by decide)

/-- The search starts at `a = 3` from partial sum `2 = 2!`, and the kernel returns `true`. -/
example : check 260 3 (Nat.factorial 3) 2 = true := check_three

/-- A one-step cut: `gcd (2!, 2^255) = 2` does not divide `1`, so the search stops at once. -/
example : check 0 2 (Nat.factorial 2) 1 = true := by decide

/-- The search is not vacuous. From partial sum `0` (no `2!`), the empty extension keeps
`2 ^ 255 ∣ 0`, and `check` returns `false` there. -/
example : check 3 3 (Nat.factorial 3) 0 = false := by decide

/-- Lin's bound applied to `B = {3, 5}`: `2 + 3! + 5! = 128` is not a multiple of `2 ^ 255`. -/
example : ¬ 2 ^ 255 ∣ 2 + ∑ a ∈ ({3, 5} : Finset ℕ), a.factorial :=
  two_pow_255_not_dvd _ (by decide)

/-- info: 'ErdosSwarm.Erdos403.erdos_403' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos403.erdos_403

/-- info: 'ErdosSwarm.Results.erdos_403' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_403

/-- info: 'ErdosSwarm.Erdos403.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos403.check_sound

/-- info: 'ErdosSwarm.Erdos403.two_pow_255_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos403.two_pow_255_not_dvd
