import ErdosSwarm

/-! The limiting factorial tail for Erdős #252 when the last cofactor has a prescribed factor. -/

open Finset ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma

-- The shift is the task's `A(k,d) = (σₖ(k)/kᵏ)(σₖ(d)/dᵏ - 1)`.
example (k d : ℕ) : lastCofactorShift k d =
    ((σ k k : ℝ) / (k : ℝ) ^ k) * ((σ k d : ℝ) / (d : ℝ) ^ k - 1) := rfl

-- The full-tsum statement for arbitrary `k ≥ 2`, `d` and `ε > 0`, with `A(k,d)` spelled out.
example {k : ℕ} (hk : 2 ≤ k) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ ∀ n u : ℕ, N ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → n / k + 1 = d * u → u.Coprime (d * M !) →
      ∃ z : ℤ, |(∑' i, sigmaTailTerm k (n + 1) i) - z - (sigmaStirlingConstant k : ℝ) -
        ((σ k k : ℝ) / (k : ℝ) ^ k) * ((σ k d : ℝ) / (d : ℝ) ^ k - 1)| < ε :=
  sigma_tail_near_stirling_add_shift hk d hε

-- At `d = 1` the shift vanishes and the plain Stirling constant `C(k)` is recovered.
example {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ ∀ n u : ℕ, N ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → n / k + 1 = u → u.Coprime M ! →
      ∃ z : ℤ, |(∑' i, sigmaTailTerm k (n + 1) i) - z - (sigmaStirlingConstant k : ℝ)| < ε := by
  obtain ⟨M, N, hM, hN, h⟩ := sigma_tail_near_stirling_add_shift hk 1 hε
  refine ⟨M, N, hM, hN, fun n u hn hd hp hq hu => ?_⟩
  obtain ⟨z, hz⟩ := h n u hn hd hp (by rw [hq, one_mul]) (by rwa [one_mul])
  exact ⟨z, by simpa only [lastCofactorShift_one, sub_zero] using hz⟩

-- For a prime `d` the shift is `σₖ(k)/(kᵏ dᵏ)`.
example {k d : ℕ} (hk : 2 ≤ k) (hdp : d.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ ∀ n u : ℕ, N ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → n / k + 1 = d * u → u.Coprime (d * M !) →
      ∃ z : ℤ, |(∑' i, sigmaTailTerm k (n + 1) i) - z - (sigmaStirlingConstant k : ℝ) -
        (σ k k : ℝ) / ((k : ℝ) ^ k * (d : ℝ) ^ k)| < ε := by
  simpa only [lastCofactorShift_prime hdp] using sigma_tail_near_stirling_add_shift hk d hε

-- Prime `d = 7`, `k = 3`: the shift is `σ₃(3)/(3³·7³) = 28/9261 = 4/1323`.
example : lastCofactorShift 3 7 = 4 / 1323 := by
  rw [lastCofactorShift_prime (by norm_num), show σ 3 3 = 28 by decide]
  norm_num

-- Composite `d = 25`: `σ₃(25)/25³ = 1 + 1/5³ + 1/25³`.
example : ((σ 3 25 : ℕ) : ℝ) / (25 : ℝ) ^ 3 = 1 + 1 / 5 ^ 3 + 1 / 25 ^ 3 := by
  rw [show σ 3 25 = 15751 by decide]
  norm_num

-- Hence the shift at `k = 3`, `d = 25` is `(28/27)(1/5³ + 1/25³) = 3528/421875`.
example : lastCofactorShift 3 25 = (28 / 27) * (1 / 5 ^ 3 + 1 / 25 ^ 3) := by
  rw [lastCofactorShift, show σ 3 3 = 28 by decide, show σ 3 25 = 15751 by decide]
  norm_num

-- The composite statement itself, with the shift `(28/27)(1/5³ + 1/25³)`.
example {ε : ℝ} (hε : 0 < ε) :
    ∃ M N : ℕ, 0 < M ∧ 0 < N ∧ ∀ n u : ℕ, N ≤ n → (3 !) ^ 3 ∣ n →
      (∀ j ∈ Ico 1 3, (n / j + 1).Prime) → n / 3 + 1 = 25 * u → u.Coprime (25 * M !) →
      ∃ z : ℤ, |(∑' i, sigmaTailTerm 3 (n + 1) i) - z - (sigmaStirlingConstant 3 : ℝ) -
        (28 / 27) * (1 / 5 ^ 3 + 1 / 25 ^ 3)| < ε := by
  have hA : lastCofactorShift 3 25 = (28 / 27) * (1 / 5 ^ 3 + 1 / 25 ^ 3) := by
    rw [lastCofactorShift, show σ 3 3 = 28 by decide, show σ 3 25 = 15751 by decide]
    norm_num
  simpa only [hA] using sigma_tail_near_stirling_add_shift (k := 3) (by norm_num) 25 hε

-- The exact last-term form of the Stirling prefix that the proof uses.
example {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k -
          (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
            ((n + k).descFactorial k : ℝ) ∧
        sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k -
          (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
            ((n + k).descFactorial k : ℝ) ≤ B / ((n : ℝ) + 1) :=
  sigma_tail_prefix_stirling_approx_last_exact hk

#print axioms ErdosSwarm.Erdos252.sigma_tail_near_stirling_add_shift
#print axioms ErdosSwarm.Erdos252.last_cofactor_excess_bounds
#print axioms ErdosSwarm.Erdos252.lastCofactorShift_prime
#print axioms ErdosSwarm.Erdos252.sigma_tail_prefix_stirling_approx_last_exact
#print axioms ErdosSwarm.Erdos252.sigma_tail_prefix_stirling_approx_last
