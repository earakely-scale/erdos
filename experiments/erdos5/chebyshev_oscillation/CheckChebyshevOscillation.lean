import ErdosSwarm

/-! Check the quotient sum at zero and six, and recover late witnesses for each slope. -/

open Filter Finset
open ErdosSwarm.Erdos5

namespace CheckChebyshevOscillation

example (N : ℕ) :
    Real.log (N.factorial : ℝ) = ∑ k ∈ Icc 1 N, Chebyshev.psi ((N / k : ℕ) : ℝ) :=
  log_factorial_eq_sum_psi_div N

example (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, (1 - ε) * N ≤ Chebyshev.psi N :=
  frequently_one_sub_mul_le_psi hε

example (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, Chebyshev.psi N ≤ (1 + ε) * N :=
  frequently_psi_le_one_add_mul hε

example : Real.log ((0 : ℕ).factorial : ℝ) = 0 := by
  simpa only [Icc_eq_empty_of_lt (by decide : 0 < 1), sum_empty] using
    log_factorial_eq_sum_psi_div 0

-- At N = 6, the quotients are 6, 3, 2, 1, 1, 1, and ψ(1) vanishes.
example : Real.log 720 = Chebyshev.psi 6 + Chebyshev.psi 3 + Chebyshev.psi 2 := by
  have h := log_factorial_eq_sum_psi_div 6
  rw [show Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide] at h
  norm_num [Nat.factorial, Chebyshev.psi_one] at h
  linarith

example (B : ℕ) : ∃ N ≥ B, (9 / 10 : ℝ) * N ≤ Chebyshev.psi N := by
  have h := frequently_atTop.mp
    (frequently_one_sub_mul_le_psi (by norm_num : 0 < (1 / 10 : ℝ))) B
  norm_num at h ⊢
  exact h

example (B : ℕ) : ∃ N ≥ B, Chebyshev.psi N ≤ (11 / 10 : ℝ) * N := by
  have h := frequently_atTop.mp
    (frequently_psi_le_one_add_mul (by norm_num : 0 < (1 / 10 : ℝ))) B
  norm_num at h ⊢
  exact h

#print axioms log_factorial_eq_sum_psi_div
#print axioms frequently_one_sub_mul_le_psi
#print axioms frequently_psi_le_one_add_mul

end CheckChebyshevOscillation
