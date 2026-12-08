import ErdosSwarm

/-!
# Check: Erdős #418, the cototient reduction (step B1)

Restates the four reduction facts of `ErdosSwarm.Erdos418` through the root import, then
specializes two of them and evaluates both sides:

* `two_pow_mul_sub_totient` at `a = 3`, `t = 15`: `120 - φ 120 = 120 - 32 = 88` and
  `2^2·(30 - φ 15) = 4·(30 - 8) = 88`.
* `two_mul_prime_pow_sub_totient` at `q = 7`, `b = 2`: `98 - φ 49 = 98 - 42 = 56 = 7·8`.
-/

open scoped Nat

namespace CheckErdos418Reduction

open ErdosSwarm.Erdos418

-- The four statements, restated

example {a t : ℕ} (ha : 0 < a) (ht : Odd t) :
    2 ^ a * t - φ (2 ^ a * t) = 2 ^ (a - 1) * (2 * t - φ t) :=
  two_pow_mul_sub_totient ha ht

example {t : ℕ} (ht : Odd t) (h : φ t % 4 = 2) :
    ∃ q b, q.Prime ∧ q % 4 = 3 ∧ 0 < b ∧ t = q ^ b :=
  eq_prime_pow_of_totient_mod_four ht h

example {q b : ℕ} (hq : q.Prime) (hb : 0 < b) :
    2 * q ^ b - φ (q ^ b) = q ^ (b - 1) * (q + 1) :=
  two_mul_prime_pow_sub_totient hq hb

example {n : ℕ} (hn : Odd n) (h1 : 1 < n) : Odd (n - φ n) :=
  odd_sub_totient hn h1

-- Statement 1 at `a = 3`, `t = 15`

theorem one_at_3_15 : 2 ^ 3 * 15 - φ (2 ^ 3 * 15) = 2 ^ (3 - 1) * (2 * 15 - φ 15) :=
  two_pow_mul_sub_totient (by norm_num) (by decide)

/-- Left side: `φ 120 = 32`, so `120 - 32 = 88`. -/
example : 2 ^ 3 * 15 - φ (2 ^ 3 * 15) = 88 := by decide

/-- Right side: `φ 15 = 8`, so `4·(30 - 8) = 88`. -/
example : 2 ^ (3 - 1) * (2 * 15 - φ 15) = 88 := by decide

-- Statement 3 at `q = 7`, `b = 2`

theorem three_at_7_2 : 2 * 7 ^ 2 - φ (7 ^ 2) = 7 ^ (2 - 1) * (7 + 1) :=
  two_mul_prime_pow_sub_totient (by norm_num) (by norm_num)

/-- Left side: `φ 49 = 42`, so `98 - 42 = 56`. -/
example : 2 * 7 ^ 2 - φ (7 ^ 2) = 56 := by decide

/-- Right side: `7·8 = 56`. -/
example : 7 ^ (2 - 1) * (7 + 1) = 56 := by decide

end CheckErdos418Reduction

#print axioms ErdosSwarm.Erdos418.two_pow_mul_sub_totient
#print axioms ErdosSwarm.Erdos418.eq_prime_pow_of_totient_mod_four
#print axioms ErdosSwarm.Erdos418.two_mul_prime_pow_sub_totient
#print axioms ErdosSwarm.Erdos418.odd_sub_totient
#print axioms CheckErdos418Reduction.one_at_3_15
#print axioms CheckErdos418Reduction.three_at_7_2
