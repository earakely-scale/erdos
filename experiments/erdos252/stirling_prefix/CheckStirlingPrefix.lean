import ErdosSwarm

/-! Check the prime-pattern estimate and its smallest admissible input. -/

open Finset ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma

example (k : ℕ) (hk : 2 ≤ k) :
    let C : ℚ := ∑ j ∈ Icc 1 k, (σ k j : ℚ) * k.stirlingSecond j / (j : ℚ) ^ k
    ∃ B > (0 : ℝ), ∀ n ≥ k ^ 2, (k !) ^ k ∣ n →
      (∀ j ∈ Icc 1 k, (n / j + 1).Prime) → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - C ∧
          sigmaTailPrefix k (n + 1) - z - C ≤ B / ((n : ℝ) + 1) :=
  sigma_tail_prefix_stirling_approx hk

private theorem boundary_primes : ∀ j ∈ Icc 1 2, (4 / j + 1).Prime := by
  intro j hj
  obtain ⟨_, _⟩ := mem_Icc.mp hj
  interval_cases j <;> decide

private theorem prefix_two_five : sigmaTailPrefix 2 5 = 103 / 15 := by
  norm_num [sigmaTailPrefix, sum_range_succ, sigmaTailTerm, Nat.factorial,
    show σ 2 5 = 26 by decide, show σ 2 6 = 50 by decide]

private theorem constant_two :
    (∑ j ∈ Icc 1 2, (σ 2 j : ℚ) * Nat.stirlingSecond 2 j / (j : ℚ) ^ 2) = 9 / 4 := by
  rw [show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)]
  norm_num [Nat.stirlingSecond, show σ 2 1 = 1 by decide, show σ 2 2 = 5 by decide]

example : ∃ B > (0 : ℝ), ∃ z : ℤ,
    0 ≤ 103 / 15 - (z : ℝ) - 9 / 4 ∧ 103 / 15 - (z : ℝ) - 9 / 4 ≤ B / 5 := by
  obtain ⟨B, hB, h⟩ := sigma_tail_prefix_stirling_approx (k := 2) (by decide)
  obtain ⟨z, hz⟩ := h 4 (by decide) (by decide) boundary_primes
  refine ⟨B, hB, z, ?_⟩
  norm_num [sigmaStirlingConstant, constant_two, prefix_two_five] at hz ⊢
  exact hz

example : sigmaTailPrefix 2 5 - (4 : ℤ) - (9 / 4 : ℝ) = 37 / 60 := by
  rw [prefix_two_five]
  norm_num

#print axioms ErdosSwarm.Erdos252.sigma_tail_prefix_stirling_approx
