import ErdosSwarm

/-! # Checking Erdős Problem 1141, `variants.mertens_third` (Mertens' third theorem, weak form) -/

open Nat Set

namespace Erdos1141

/-- The FC statement (FC 1141.lean:81-82), restated token for token, proved by the module
theorem. -/
example (n : ℕ) (hn : 3 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
  ErdosSwarm.Erdos1141Mertens.mertens_third n hn

/-- The same literal statement, proved by the Results export. -/
example (n : ℕ) (hn : 3 ≤ n) :
    1 / (3 * Real.log n) ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
  ErdosSwarm.Results.erdos_1141_variants_mertens_third n hn

end Erdos1141

/-- Both exports have the FC type. -/
example : type_of% @Erdos1141.erdos_1141.variants.mertens_third :=
  ErdosSwarm.Erdos1141Mertens.mertens_third
example : type_of% @Erdos1141.erdos_1141.variants.mertens_third :=
  ErdosSwarm.Results.erdos_1141_variants_mertens_third

open ErdosSwarm.Erdos1141Mertens

/-- Both ranges are used: `n = 3` (smallest case, from the kernel walk), `n = 1024` (the seam,
also from the walk) and `n = 10 ^ 6` (from the Abel tail). -/
example : 1 / (3 * Real.log 3) ≤ Q 3 := mertens_third 3 (by norm_num)
example : 1 / (3 * Real.log 1024) ≤ Q 1024 := by
  exact_mod_cast small.1 1024 (by norm_num) le_rfl (by norm_num)
example : 1 / (3 * Real.log (10 ^ 6 : ℕ)) ≤ Q (10 ^ 6) := large _ (by norm_num)

/-- `Q 3 = 1/3` and the bound at `n = 3` says `log 3 ≥ 1`: the walk's first step. -/
example : Q 3 = 1 / 3 := by
  unfold Q
  rw [show (Finset.range (3 + 1)).filter Nat.Prime = {2, 3} by decide]
  norm_num

/-- The certified seam values: `Q 1024 ≥ 0.0806` and `S 1024 ≥ 7.7 log 2`. -/
example : (806 / 10000 : ℝ) ≤ Q 1024 ∧ 77 / 10 * Real.log 2 ≤ S 1024 := small.2

/-- Mertens' first theorem, upper half, at `n = 1`: `S 1 = 0 ≤ log 1 + log 4`. -/
example : S 1 ≤ Real.log (1 : ℕ) + Real.log 4 := S_le 1 one_pos

/-- The primality test agrees with `Nat.Prime` (spot checks). -/
example : pB 1021 = true ∧ pB 1023 = false ∧ pB 2 = true ∧ pB 1 = false := by decide +kernel

/-- info: 'ErdosSwarm.Erdos1141Mertens.mertens_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1141Mertens.mertens_third

/-- info: 'ErdosSwarm.Results.erdos_1141_variants_mertens_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1141_variants_mertens_third
