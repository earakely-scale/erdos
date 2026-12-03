import ErdosSwarm.Erdos30FactorialBounds
import ErdosSwarm.Erdos30FactorialResidues
import ErdosSwarm.Erdos30TwoIntervalBounds

/-!
# A prime interval of ratio 457/500 and a partial Sidon bound for Erdős #30

The two balanced factorial rows at scale 27720 bound Chebyshev's `ψ` from below
and above. Their strict logarithmic comparison gives a prime in `((457/500)x, x]`
for every sufficiently large real `x`. The fixed-ratio Singer theorem then gives
the eventual coefficient `√(457/500)` for the largest Sidon subset of `{1,…,N}`.
The coefficient 1 in the classical asymptotic is recalled in
[Bailleul–Riblet, equation (1)](https://arxiv.org/abs/2605.03181).
-/

namespace ErdosSwarm.Erdos30

open FactorialInterval Filter

/-- The factorial certificate gives an actual prime above the strict lower endpoint. -/
theorem eventually_exists_prime_457_div_500 :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (457 / 500 : ℝ) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  apply eventually_exists_prime_of_psi_slopes
    (A := logSlope lowerRow / (15 * 27720))
    (B := 90 * logSlope upperRow / (89 * 58 * 27720)) (by norm_num)
  · linarith only [slope_margin]
  · intro L hL
    refine eventually_mul_le_psi_of_le_mul_psi (D := 27720) (s := 15)
      (F := factorialLogSum 27720 lowerRow) (by decide) (by norm_num) ?_ ?_ hL
    · exact tendsto_balanced_log_factorial_sum_div (by decide) lowerRow lowerRow_balance
    · apply factorialLogSum_le_mul_psi (by decide) lowerRow_balance
      intro k hk
      exact_mod_cast lowerRow_weight_le k hk
  · intro U hU
    refine eventually_psi_le_mul_of_mul_psi_sub_le (D := 27720) (K := 90) (s := 58)
      (F := factorialLogSum 27720 upperRow) (E := logSlope upperRow)
      (by decide) (by decide) (by decide) (by norm_num) ?_ ?_ ?_
    · exact tendsto_balanced_log_factorial_sum_div (by decide) upperRow upperRow_balance
    · apply mul_psi_sub_le_factorialLogSum (by decide) (by decide) (by decide)
        upperRow_balance upperRow_weight_nonneg
      intro k hk hlt
      exact_mod_cast upperRow_weight_ge k hk hlt
    · simpa only [Nat.cast_ofNat, show (90 : ℝ) - 1 = 89 by norm_num] using hU

/-- An unconditional partial lower bound for the Sidon maximum in Erdős #30. -/
theorem eventually_sqrt_457_div_500_mul_sqrt_le_h :
    ∀ᶠ N : ℕ in atTop, Real.sqrt (457 / 500 : ℝ) * Real.sqrt N ≤ (_root_.Erdos30.h N : ℝ) := by
  apply eventually_sqrt_mul_sqrt_le_h_of_primePow_intervals _ (by norm_num)
  filter_upwards [eventually_exists_prime_457_div_500] with x ⟨p, hp, hlo, hhi⟩
  exact ⟨p, hp.isPrimePow, hlo.le, hhi⟩

end ErdosSwarm.Erdos30
