import ErdosSwarm

/-! Check the last-cofactor estimate at a composite cofactor with exact relative excess. -/

open Finset ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma

example {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → ∀ η : ℝ, 0 ≤ η →
      (σ k (n / k + 1) : ℝ) ≤ (1 + η) * (n / k + 1 : ℕ) ^ k → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ∧
          sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ≤
            B / ((n : ℝ) + 1) + (σ k k : ℝ) * η :=
  sigma_tail_prefix_stirling_approx_last hk

-- At n = 16 the first cofactor is 17 and the last is 9, with σ₂(9) = 91.
private theorem prime_before_last : ∀ j ∈ Ico 1 2, (16 / j + 1).Prime := by
  intro j hj
  have h : j = 1 := by obtain ⟨_, _⟩ := mem_Ico.mp hj; omega
  subst j
  decide

example : ¬(16 / 2 + 1).Prime := by decide

private theorem prefix_at_seventeen : sigmaTailPrefix 2 17 = 5675 / 306 := by
  norm_num [sigmaTailPrefix, sum_range_succ, sigmaTailTerm, Nat.factorial,
    show σ 2 17 = 290 by decide, show σ 2 18 = 455 by decide]

example : ∃ B > (0 : ℝ), ∃ z : ℤ,
    0 ≤ 5675 / 306 - (z : ℝ) - 9 / 4 ∧
      5675 / 306 - (z : ℝ) - 9 / 4 ≤ B / 17 + 50 / 81 := by
  obtain ⟨B, hB, h⟩ := sigma_tail_prefix_stirling_approx_last (k := 2) (by decide)
  obtain ⟨z, hz⟩ := h 16 (by decide) (by decide) prime_before_last (10 / 81) (by norm_num)
    (by norm_num [show σ 2 9 = 91 by decide])
  refine ⟨B, hB, z, ?_⟩
  have hc : sigmaStirlingConstant 2 = 9 / 4 := by
    rw [sigmaStirlingConstant, show Icc 1 2 = {1, 2} by decide, sum_pair (by decide)]
    norm_num [Nat.stirlingSecond, show σ 2 1 = 1 by decide, show σ 2 2 = 5 by decide]
  norm_num [hc, prefix_at_seventeen, show σ 2 2 = 5 by decide] at hz ⊢
  exact hz

#print axioms ErdosSwarm.Erdos252.sigma_tail_prefix_stirling_approx_last
#print axioms ErdosSwarm.Erdos252.sigma_tail_prefix_stirling_approx
