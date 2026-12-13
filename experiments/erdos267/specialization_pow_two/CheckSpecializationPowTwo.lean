import ErdosSwarm

/-!
Fixture for Erdős #267, `variants.specialization_pow_two`: `∑' k, 1 / F(2^k)` is irrational
(it equals `4 - φ = (7 - √5)/2`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Real goldenRatio

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos267.erdos_267.variants.specialization_pow_two :=
  ErdosSwarm.Results.erdos_267_variants_specialization_pow_two

example : type_of% @_root_.Erdos267.erdos_267.variants.specialization_pow_two :=
  ErdosSwarm.Erdos267.specialization_pow_two

namespace Erdos267

-- the FC statement, token for token (FC 267.lean:64-65, inside `namespace Erdos267`)
example :
    Irrational <| ∑' k, 1 / (Nat.fib <| 2^k) :=
  ErdosSwarm.Results.erdos_267_variants_specialization_pow_two

end Erdos267

-- the value of the series
example : ∑' k : ℕ, (1 : ℝ) / Nat.fib (2 ^ k) = 4 - φ := ErdosSwarm.Erdos267.tsum_inv_fib_two_pow
example : (4 : ℝ) - φ = (7 - √5) / 2 := by ring

-- the first terms: F(1) = F(2) = 1, F(4) = 3, F(8) = 21
example : Nat.fib (2 ^ 0) = 1 ∧ Nat.fib (2 ^ 1) = 1 ∧ Nat.fib (2 ^ 2) = 3 ∧ Nat.fib (2 ^ 3) = 21 := by
  decide

-- partial sums 1 + 1 + 1/3 = 3 - F(3)/F(4) and 1 + 1 + 1/3 + 1/21 = 3 - F(7)/F(8) = 50/21
example : ∑ k ∈ Finset.range 3, (1 : ℝ) / Nat.fib (2 ^ k) = 3 - ErdosSwarm.Erdos267.r 4 :=
  ErdosSwarm.Erdos267.partial_sum 1
example : ∑ k ∈ Finset.range 4, (1 : ℝ) / Nat.fib (2 ^ k) = 50 / 21 := by
  rw [ErdosSwarm.Erdos267.partial_sum 2, ErdosSwarm.Erdos267.r]
  norm_num [Nat.fib_add_two]

-- the telescoping step at k = 3: F(3)/F(4) - F(7)/F(8) = 1/F(8), i.e. 2/3 - 13/21 = 1/21
example : (Nat.fib 3 : ℝ) / Nat.fib 4 - (Nat.fib 7 : ℝ) / Nat.fib 8 = 1 / Nat.fib 8 :=
  ErdosSwarm.Erdos267.ratio_sub_ratio 3 ⟨1, rfl⟩

-- Cassini at n = 4: F(4) F(6) - F(5)² = 3·8 - 25 = -1
example : (Nat.fib 4 : ℤ) * Nat.fib 6 - (Nat.fib 5 : ℤ) ^ 2 = -1 := by
  simpa using ErdosSwarm.Erdos267.cassini 4

/--
info: 'ErdosSwarm.Results.erdos_267_variants_specialization_pow_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_267_variants_specialization_pow_two

/--
info: 'ErdosSwarm.Erdos267.hasSum_inv_fib_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos267.hasSum_inv_fib_two_pow
