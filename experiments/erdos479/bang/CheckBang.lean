import ErdosSwarm

/-! Check Bang's theorem for base 2 at `m = 2, 5, 12` (primes `3, 31, 13`), the FC statement
`Erdos479.erdos_479.variants.neg_two_pow` with the instances `6 ∣ 2^6 + 2` and
`20 ∣ 2^20 + 4`, and the axioms of both theorems. -/

open ErdosSwarm.Erdos479

-- Bang's theorem, restated.
example : ∀ m : ℕ, 2 ≤ m → m ≠ 6 → ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = m :=
  exists_prime_orderOf_two_eq

-- `m = 6` is the exception: `2^6 - 1 = 63 = 3^2 · 7`, and `2` has order `2` mod `3`, `3` mod `7`.
example : 2 ^ 6 - 1 = 3 ^ 2 * 7 := by norm_num

-- The witnesses `p = 3, 31, 13` for `m = 2, 5, 12`, checked directly.
example : orderOf (2 : ZMod 3) = 2 := by
  rw [orderOf_eq_iff (by norm_num)]; decide
example : orderOf (2 : ZMod 31) = 5 := by
  rw [orderOf_eq_iff (by norm_num)]; decide
example : orderOf (2 : ZMod 13) = 12 := by
  rw [orderOf_eq_iff (by norm_num)]; decide

-- The theorem at the same `m`.
example : ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = 2 := exists_prime_orderOf_two_eq 2 le_rfl (by decide)
example : ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = 5 := exists_prime_orderOf_two_eq 5 (by decide) (by decide)
example : ∃ p, p.Prime ∧ orderOf (2 : ZMod p) = 12 :=
  exists_prime_orderOf_two_eq 12 (by decide) (by decide)

-- The FC statement, restated verbatim and via `type_of%`.
example : ∀ i ≥ 1, { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ i) [ZMOD (n : ℤ)] }.Infinite := neg_two_pow
example : type_of% @_root_.Erdos479.erdos_479.variants.neg_two_pow := neg_two_pow
example : type_of% @_root_.Erdos479.erdos_479.variants.neg_two_pow :=
  ErdosSwarm.Results.erdos_479_variants_neg_two_pow

-- Instances: `6 ∣ 2^6 + 2` (i = 1) and `20 ∣ 2^20 + 4` (i = 2).
example : (6 : ℕ) ∈ { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ 1) [ZMOD (n : ℤ)] } := by
  show (2 : ℤ) ^ 6 ≡ -(2 ^ 1) [ZMOD 6]; decide
example : (20 : ℕ) ∈ { n : ℕ | (2 : ℤ) ^ n ≡ -(2 ^ 2) [ZMOD (n : ℤ)] } := by
  show (2 : ℤ) ^ 20 ≡ -(2 ^ 2) [ZMOD 20]; decide
example : 6 ∣ 2 ^ 6 + 2 ∧ 20 ∣ 2 ^ 20 + 4 := by norm_num

/-- info: 'ErdosSwarm.Erdos479.exists_prime_orderOf_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_prime_orderOf_two_eq

/-- info: 'ErdosSwarm.Erdos479.neg_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms neg_two_pow

/-- info: 'ErdosSwarm.Results.erdos_479_variants_neg_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_479_variants_neg_two_pow
