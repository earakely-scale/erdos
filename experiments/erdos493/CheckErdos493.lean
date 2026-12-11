import ErdosSwarm

/-! # Checking Erdős Problem 493 (`k = 2`, Seamans) -/

open ErdosSwarm.Erdos493

/-- The FC statement, restated token for token, proved by the module theorem. -/
example :
    ∃ k : ℕ, ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∃ a : Fin k → ℤ,
        (∀ i : Fin k, (2 : ℤ) ≤ a i) ∧
        (∏ i : Fin k, a i) - (∑ i : Fin k, a i) = n :=
  ErdosSwarm.Erdos493.erdos_493

/-- The same literal statement, proved by the Results export. -/
example :
    ∃ k : ℕ, ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∃ a : Fin k → ℤ,
        (∀ i : Fin k, (2 : ℤ) ≤ a i) ∧
        (∏ i : Fin k, a i) - (∑ i : Fin k, a i) = n :=
  ErdosSwarm.Results.erdos_493

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos493.erdos_493 := ErdosSwarm.Erdos493.erdos_493
example : type_of% @_root_.Erdos493.erdos_493 := ErdosSwarm.Results.erdos_493

/-- The witness for `n = 0` is `(2, 2)`: `4 − 4 = 0`. -/
example : pair 0 = ![2, 2] := by decide
example : (∏ i : Fin 2, pair 0 i) - (∑ i : Fin 2, pair 0 i) = 0 := pair_spec 0

/-- `n = 10`: `(2, 12)`, `24 − 14 = 10`. -/
example : pair 10 = ![2, 12] := by decide
example : (∏ i : Fin 2, pair 10 i) - (∑ i : Fin 2, pair 10 i) = 10 := by decide

/-- The identity holds for negative `n` too, but `n + 2 ≥ 2` needs `n ≥ 0`:
for `n = -1` the second entry is `1`. -/
example : (∏ i : Fin 2, pair (-1) i) - (∑ i : Fin 2, pair (-1) i) = -1 := pair_spec (-1)
example : ¬ 2 ≤ pair (-1) 1 := by decide

/-- `pair_ge_two` at `n = 0`. -/
example (i : Fin 2) : 2 ≤ pair 0 i := pair_ge_two le_rfl i

/-- info: 'ErdosSwarm.Erdos493.erdos_493' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos493.erdos_493

/-- info: 'ErdosSwarm.Results.erdos_493' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_493

/-- info: 'ErdosSwarm.Erdos493.pair_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos493.pair_spec

/-- info: 'ErdosSwarm.Erdos493.pair_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos493.pair_ge_two
