import ErdosSwarm

/-! Check the complementary-divisor bound for a cofactor coprime to `M!` through the root import. -/

open scoped Nat ArithmeticFunction.sigma
open ErdosSwarm.Erdos252

-- The general statement, for every `k ≥ 2`, `M ≥ 1` and `q` coprime to `M!`.
example {k M q : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) (hq : Nat.Coprime q M !) :
    (q : ℝ) ^ k ≤ (σ k q : ℝ) ∧ (σ k q : ℝ) ≤ (1 + 1 / (M : ℝ)) * (q : ℝ) ^ k :=
  sigma_le_of_coprime_factorial hk hM hq

-- `q = 1` is coprime to every factorial; both bounds hold with `σₖ(1) = 1`.
example {k M : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) :
    (1 : ℝ) ≤ (σ k 1 : ℝ) ∧ (σ k 1 : ℝ) ≤ 1 + 1 / (M : ℝ) := by
  have h := sigma_le_of_coprime_factorial (q := 1) hk hM (Nat.coprime_one_left _)
  rwa [Nat.cast_one, one_pow, mul_one] at h

example (k : ℕ) : σ k 1 = 1 := by simp

-- A composite example: `q = 49 = 7²` is coprime to `5! = 120`, `k = 4`, `M = 5`.
example : Nat.Coprime 49 5 ! := by decide

private theorem sigma_four_49 : σ 4 49 = 5767203 := by decide

example : (σ 4 49 : ℝ) = 5767203 := by exact_mod_cast sigma_four_49

example : (49 : ℝ) ^ 4 ≤ (σ 4 49 : ℝ) ∧ (σ 4 49 : ℝ) ≤ (1 + 1 / (5 : ℝ)) * (49 : ℝ) ^ 4 := by
  have h := sigma_le_of_coprime_factorial (k := 4) (M := 5) (q := 49)
    (by decide) (by decide) (by decide)
  exact_mod_cast h

-- The same numbers directly: `49⁴ = 5764801 ≤ 5767203 ≤ 6/5 · 5764801`.
example : (5764801 : ℝ) ≤ 5767203 ∧ (5767203 : ℝ) ≤ 6 / 5 * 5764801 := by norm_num

-- The divisor `7` of `49` exceeds `M = 5`.
example : 5 < 7 := lt_of_dvd_of_coprime_factorial (q := 49) (M := 5) (by decide) (by decide)
  (by decide) (by decide)

-- The telescoping tail.
example (N : ℕ) : ∑ d ∈ Finset.Icc 6 N, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / 5 :=
  sum_Icc_inv_sq_le_inv (M := 5) (by decide) N

-- The factorial congruence: `k * M! ∣ n` makes `n / k + 1` coprime to `M!`, also for `k = 0`.
example {k M n : ℕ} (h : k * M ! ∣ n) : Nat.Coprime (n / k + 1) M ! :=
  coprime_cofactor_factorial h

example {M : ℕ} : Nat.Coprime (0 / 0 + 1) M ! := coprime_cofactor_factorial (by simp)

-- `k = 2`, `M = 5`, `n = 3 · 2 · 5! = 720`: the cofactor `720 / 2 + 1 = 361 = 19²` is composite.
example : 720 / 2 + 1 = 19 ^ 2 := by norm_num

example : Nat.Coprime (720 / 2 + 1) 5 ! := coprime_cofactor_factorial (k := 2) (by decide)

-- The cofactor bound in the shape the `(k - 1)`-tuple step consumes.
example {k M n : ℕ} (hk : 2 ≤ k) (hM : 1 ≤ M) (h : k * M ! ∣ n) :
    (σ k (n / k + 1) : ℝ) ≤ (1 + 1 / (M : ℝ)) * ((n / k + 1 : ℕ) : ℝ) ^ k :=
  (sigma_cofactor_le hk hM h).2

example : (σ 2 (720 / 2 + 1) : ℝ) ≤ (1 + 1 / (5 : ℝ)) * ((720 / 2 + 1 : ℕ) : ℝ) ^ 2 :=
  (sigma_cofactor_le (k := 2) (M := 5) (n := 720) (by decide) (by decide) (by decide)).2

-- `qᵏ ≤ σₖ(q)` needs `k ≠ 0` only at `q = 0`.
example (q : ℕ) : q ^ 3 ≤ σ 3 q := pow_le_sigma (by decide) q

#print axioms sum_Icc_inv_sq_le_inv
#print axioms lt_of_dvd_of_coprime_factorial
#print axioms pow_le_sigma
#print axioms sigma_le_of_coprime_factorial
#print axioms coprime_cofactor_factorial
#print axioms sigma_cofactor_le
