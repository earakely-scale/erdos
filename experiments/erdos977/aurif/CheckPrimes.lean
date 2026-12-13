import ErdosSwarm

/-!
# Fixture: Erdős #977, `variants.schinzel`, Aurifeuillian route T1 (prime factors)

Checks through `import ErdosSwarm` that:
* the Formal Conjectures statement `Erdos977.erdos_977.variants.schinzel`, restated token for
  token, follows via `schinzel_of_size` from the size bound of task T2, stated here with exactly
  the type of T2's `m_lt_norm_cyclotomic`;
* at `m = 7` (`n = 28`): `F β 7 = 113` and `F (-β) 7 = 29`, `N(β^7 - 1) · N(β^7 + 1) =
  113 · 145 = 4^7 + 1`, both primes are `≡ 1 (mod 28)` as `new_prime` says, and `113 > 56`
  gives `2 · 28 < P(2^28 - 1)` through `two_mul_lt_of_prime_dvd_F`;
* `two_mul_lt_of_lt_F` at `m = 7`, from `7 < 113` and `7 < 29`;
* at `m = 9`: the norms `N(β^9 - 1) = 481 = 13 · 37` and `N(β^9 + 1) = 545 = 5 · 109`, `3 ∣ m`,
  and `F β 9 = 37`, `F (-β) 9 = 109 = 3 · 36 + 1` have no factor `3` (consistent with
  `old_prime`), and `37 ≡ 109 ≡ 1 (mod 36)`;
* the main theorems use only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Erdos977

open Polynomial ErdosSwarm.Erdos977Aurif.Primes

/-- The FC statement `erdos_977.variants.schinzel`, token for token, from T2's size bound. -/
example (hsize : ∀ m : ℕ, Odd m → 7 ≤ m →
      (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧
        (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm) :
    ∀ n : ℕ, 12 < n → 2 * n < Nat.maxPrimeFac (2 ^ n - 1) :=
  schinzel_of_size hsize

example (hsize : ∀ m : ℕ, Odd m → 7 ≤ m →
      (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧
        (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm) :
    type_of% @Erdos977.erdos_977.variants.schinzel :=
  schinzel_of_size hsize

/-- `F β 7 = 113`: `Φ₇ = 1 + X + ⋯ + X⁶`. -/
theorem F_β_seven : F β 7 = 113 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [F, cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_add, eval_pow, eval_X, eval_zero]
  decide

/-- `F (-β) 7 = 29`. -/
theorem F_neg_β_seven : F (-β) 7 = 29 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [F, cyclotomic_prime]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_add, eval_pow, eval_X, eval_zero]
  decide

/-- The two Aurifeuillian factors at `m = 7`, and `new_prime`'s congruence for `113` and `29`. -/
example : (β ^ 7 - 1).norm = 113 ∧ (β ^ 7 + 1).norm = 145 ∧ (113 : ℤ) * 145 = 4 ^ 7 + 1 ∧
    4 * 7 ∣ 113 - 1 ∧ 4 * 7 ∣ 29 - 1 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩

example : 4 * 7 ∣ 113 - 1 :=
  new_prime (Or.inl rfl) ⟨3, rfl⟩ (by norm_num) (by norm_num) (by rw [F_β_seven]; norm_num)

example : 4 * 7 ∣ 29 - 1 :=
  new_prime (Or.inr rfl) ⟨3, rfl⟩ (by norm_num) (by norm_num) (by rw [F_neg_β_seven]; norm_num)

/-- `n = 28`: the prime `113 > 56` of `F β 7` bounds `P(2^28 - 1)`. -/
example : 2 * (4 * 7) < (2 ^ (4 * 7) - 1).maxPrimeFac :=
  two_mul_lt_of_prime_dvd_F (Or.inl rfl) ⟨3, rfl⟩ (by norm_num : Nat.Prime 113)
    (by rw [F_β_seven]; norm_num) (by norm_num)

/-- `n = 28` through the main step, from `7 < F β 7` and `7 < F (-β) 7`. -/
example : 2 * (4 * 7) < (2 ^ (4 * 7) - 1).maxPrimeFac :=
  two_mul_lt_of_lt_F ⟨3, rfl⟩ (by rw [F_β_seven]; norm_num) (by rw [F_neg_β_seven]; norm_num)

/-- `F β 9 = 37`: `Φ₉ = 1 + X³ + X⁶`, and `Φ₉(β) = -1 - 6i`. -/
theorem F_β_nine : F β 9 = 37 := by
  rw [F, show (9 : ℕ) = 3 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_add, eval_pow, eval_X, eval_zero]
  decide

/-- `F (-β) 9 = 109`: `Φ₉(-β) = 3 - 10i`. -/
theorem F_neg_β_nine : F (-β) 9 = 109 := by
  rw [F, show (9 : ℕ) = 3 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, eval_add, eval_pow, eval_X, eval_zero]
  decide

/-- The `m = 9` norms: `N(β^9 - 1) = 481 = 13 · 37` and `N(β^9 + 1) = 545 = 5 · 109`, with
`481 · 545 = 4^9 + 1`. -/
example : (β ^ 9 - 1).norm = 481 ∧ (β ^ 9 + 1).norm = 545 ∧ ((-β) ^ 9 - 1).norm = 545 ∧
    (481 : ℤ) = 13 * 37 ∧ (545 : ℤ) = 5 * 109 ∧ (481 : ℤ) * 545 = 4 ^ 9 + 1 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

/-- `m = 9 = 3²`: `F β 9 = N(β^9 - 1) / N(β^3 - 1) = 481 / 13 = 37` and
`F (-β) 9 = 545 / 5 = 109`; neither is divisible by `3` (consistent with `old_prime`), and both
are `≡ 1 (mod 36)` (as `new_prime` says). -/
example : F β 9 = 37 ∧ F (-β) 9 = 109 ∧ (β ^ 3 - 1).norm = 13 ∧ ((-β) ^ 3 - 1).norm = 5 ∧
    ¬ (3 : ℤ) ∣ F β 9 * F (-β) 9 ∧ 4 * 9 ∣ 37 - 1 ∧ 4 * 9 ∣ 109 - 1 := by
  refine ⟨F_β_nine, F_neg_β_nine, by decide, by decide, ?_, by norm_num, by norm_num⟩
  rw [F_β_nine, F_neg_β_nine]
  decide

example : 4 * 9 ∣ 37 - 1 :=
  new_prime (Or.inl rfl) ⟨4, rfl⟩ (by norm_num) (by norm_num) (by rw [F_β_nine]; norm_num)

/--
info: 'ErdosSwarm.Erdos977Aurif.Primes.schinzel_of_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977Aurif.Primes.schinzel_of_size

/--
info: 'ErdosSwarm.Erdos977Aurif.Primes.two_mul_lt_of_lt_F' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977Aurif.Primes.two_mul_lt_of_lt_F

/--
info: 'ErdosSwarm.Erdos977Aurif.Primes.new_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977Aurif.Primes.new_prime

/--
info: 'ErdosSwarm.Erdos977Aurif.Primes.old_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977Aurif.Primes.old_prime

end Erdos977
