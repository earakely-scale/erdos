import ErdosSwarm

/-! # Lower windows for the normalized-gap prefix mean and the nth-prime ratio -/

open Filter Real
open scoped Topology

namespace ErdosSwarm.Erdos5

example : Tendsto (fun y : ℕ =>
    ((Nat.primeCounting y : ℝ) * log y - Chebyshev.psi y) / y) atTop (𝓝 0) :=
  tendsto_primeCounting_mul_log_sub_psi_div

example {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      1 - ε ≤ (Nat.nth Nat.Prime N : ℝ) / (N * log N) :=
  exists_mul_window_le_nth_prime_div hε

example {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      1 - ε ≤ normalizedGapMean N :=
  exists_mul_window_le_normalizedGapMean hε

example : ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N : ℕ, X ≤ N ∧ N ≤ D * X ∧
    9 / 10 ≤ (Nat.nth Nat.Prime N : ℝ) / (N * log N) := by
  obtain ⟨D, hD, hw⟩ := exists_mul_window_le_nth_prime_div (show (0 : ℝ) < 1 / 10 by norm_num)
  refine ⟨D, hD, hw.mono ?_⟩
  rintro X ⟨N, hN, hr⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hN
  exact ⟨N, hlo, hhi, by linarith⟩

example : ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N : ℕ, X ≤ N ∧ N ≤ D * X ∧
    9 / 10 ≤ normalizedGapMean N := by
  obtain ⟨D, hD, hw⟩ := exists_mul_window_le_normalizedGapMean (show (0 : ℝ) < 1 / 10 by norm_num)
  refine ⟨D, hD, hw.mono ?_⟩
  rintro X ⟨N, hN, hm⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hN
  exact ⟨N, hlo, hhi, by linarith⟩

example {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, 1 - ε ≤ normalizedGapMean N := by
  obtain ⟨D, _, hw⟩ := exists_mul_window_le_normalizedGapMean hε
  refine frequently_atTop.mpr fun M => ?_
  obtain ⟨X, ⟨N, hN, hm⟩, hMX⟩ := (hw.and (eventually_ge_atTop M)).exists
  exact ⟨N, hMX.trans (Finset.mem_Icc.mp hN).1, hm⟩

end ErdosSwarm.Erdos5

#print axioms ErdosSwarm.Erdos5.tendsto_primeCounting_mul_log_sub_psi_div
#print axioms ErdosSwarm.Erdos5.exists_mul_window_le_nth_prime_div
#print axioms ErdosSwarm.Erdos5.exists_mul_window_le_normalizedGapMean
