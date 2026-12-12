import ErdosSwarm

/-! Check Erdős's bound `h(n!) < n` (Erdős #18, `erdos_18_upper_bound`). -/

open Filter Erdos18

/-- FC `ErdosProblems/18.lean:267-268`, token for token, from the module. -/
example : ∀ᶠ n : ℕ in atTop, practicalH (Nat.factorial n) < n :=
  ErdosSwarm.Erdos18.erdos_18_upper_bound

/-- The same statement from the Results export. -/
example : ∀ᶠ n : ℕ in atTop, practicalH (Nat.factorial n) < n :=
  ErdosSwarm.Results.erdos_18_upper_bound

/-- The explicit form: `h(n!) ≤ n - 1` from `n = 2` on; for instance `h(4!) = h(24) ≤ 3`. -/
example : practicalH 24 ≤ 3 := ErdosSwarm.Erdos18.practicalH_factorial_le (n := 4) (by norm_num)

/-- Every `m ≤ 5! = 120` is a sum of at most four distinct divisors of `120`; e.g. `m = 119`. -/
example : ∃ B : Finset ℕ, B ⊆ Nat.divisors 120 ∧ B.card ≤ 4 ∧ ∑ i ∈ B, i = 119 :=
  ErdosSwarm.Erdos18.exists_divisors_sum_factorial (n := 5) (by norm_num) (by decide)

/-- The bound needs `n ≥ 2`: `h(1!) = h(1) = 1`, so `h(n!) < n` fails at `n = 1`. -/
example : ¬ practicalH (Nat.factorial 1) < 1 := by
  rw [Nat.factorial_one, practicalH_one]
  omega

/-- info: 'ErdosSwarm.Erdos18.practicalH_factorial_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos18.practicalH_factorial_le

/-- info: 'ErdosSwarm.Erdos18.erdos_18_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos18.erdos_18_upper_bound

/-- info: 'ErdosSwarm.Results.erdos_18_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_18_upper_bound
