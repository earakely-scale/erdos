import ErdosSwarm

/-! Check the two covering results and the divisors for exponents 1, 3, 15 and 24. -/

open ErdosSwarm.Erdos418

example : Nat.Prime 509203 := prime_509203

example : ∀ j : ℕ, 1 ≤ j → ¬ Nat.Prime (509203 * 2 ^ j - 1) :=
  not_prime_509203_mul_two_pow_sub_one

example : 5 ∣ 1018405 ∧ ¬ Nat.Prime 1018405 :=
  ⟨by decide, not_prime_509203_mul_two_pow_sub_one 1 (by decide)⟩

example : 241 ∣ 4073623 ∧ ¬ Nat.Prime 4073623 :=
  ⟨by decide, not_prime_509203_mul_two_pow_sub_one 3 (by decide)⟩

example : 17 ∣ 509203 * 2 ^ 15 - 1 ∧ ¬ Nat.Prime (509203 * 2 ^ 15 - 1) :=
  ⟨by decide, not_prime_509203_mul_two_pow_sub_one 15 (by decide)⟩

example : 3 ∣ 509203 * 2 ^ 24 - 1 ∧ ¬ Nat.Prime (509203 * 2 ^ 24 - 1) :=
  ⟨by decide, not_prime_509203_mul_two_pow_sub_one 24 (by decide)⟩

#print axioms ErdosSwarm.Erdos418.prime_509203
#print axioms ErdosSwarm.Erdos418.not_prime_509203_mul_two_pow_sub_one
