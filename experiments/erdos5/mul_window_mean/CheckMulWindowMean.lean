import ErdosSwarm

/-!
# Fixture: Erdős #5, prefix means at most `1 + ε` in large multiplicative windows

Checks through `import ErdosSwarm` the window theorems of `ErdosSwarm.Erdos5MulWindowMean`.
It restates both unconditional windows and the conditional forms, reads off both scale bounds
`X ≤ N ≤ D X` on the witnesses at `ε = 1 / 10`, and derives the frequent statements there.
-/

open Filter Real

namespace ErdosSwarm.Erdos5

/-- Unconditional window, prime-ratio form. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N) ≤ 1 + ε :=
  exists_mul_window_nth_prime_div_le hε

/-- Unconditional window, prefix-mean form. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      normalizedGapMean N ≤ 1 + ε :=
  exists_mul_window_normalizedGapMean_le hε

/-- The lower window Chebyshev bound used as the hypothesis of the conditional forms. -/
example : ∀ δ > (0 : ℝ), ∃ d : ℕ, 1 < d ∧ ∀ X : ℕ, 1 ≤ X →
    ∃ y ∈ Finset.Ioc X (d * X), (1 - δ) * y ≤ Chebyshev.psi y :=
  exists_mul_window_psi_lower

/-- Conditional window, prime-ratio form. -/
example (hW : ∀ δ > (0 : ℝ), ∃ d : ℕ, 1 < d ∧ ∀ X : ℕ, 1 ≤ X →
      ∃ y ∈ Finset.Ioc X (d * X), (1 - δ) * y ≤ Chebyshev.psi y) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N) ≤ 1 + ε :=
  exists_mul_window_nth_prime_div_le_of_psi hW hε

/-- Conditional window, prefix-mean form. -/
example (hW : ∀ δ > (0 : ℝ), ∃ d : ℕ, 1 < d ∧ ∀ X : ℕ, 1 ≤ X →
      ∃ y ∈ Finset.Ioc X (d * X), (1 - δ) * y ≤ Chebyshev.psi y) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N ∈ Finset.Icc X (D * X),
      normalizedGapMean N ≤ 1 + ε :=
  exists_mul_window_normalizedGapMean_le_of_psi hW hε

/-- Both scale bounds on the prefix-mean witnesses, at `ε = 1 / 10`. -/
example : ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N : ℕ,
    X ≤ N ∧ N ≤ D * X ∧ normalizedGapMean N ≤ 1 + 1 / 10 := by
  obtain ⟨D, hD, h⟩ := exists_mul_window_normalizedGapMean_le
    (show (0 : ℝ) < 1 / 10 by norm_num)
  exact ⟨D, hD, h.mono fun X ⟨N, hN, hm⟩ =>
    ⟨N, (Finset.mem_Icc.1 hN).1, (Finset.mem_Icc.1 hN).2, hm⟩⟩

/-- Both scale bounds on the prime-ratio witnesses, at `ε = 1 / 10`. -/
example : ∃ D : ℕ, 1 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ N : ℕ,
    X ≤ N ∧ N ≤ D * X ∧ (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N) ≤ 1 + 1 / 10 := by
  obtain ⟨D, hD, h⟩ := exists_mul_window_nth_prime_div_le
    (show (0 : ℝ) < 1 / 10 by norm_num)
  exact ⟨D, hD, h.mono fun X ⟨N, hN, hm⟩ =>
    ⟨N, (Finset.mem_Icc.1 hN).1, (Finset.mem_Icc.1 hN).2, hm⟩⟩

/-- The frequent statements at `ε = 1 / 10`. -/
example :
    (∃ᶠ N : ℕ in atTop, normalizedGapMean N ≤ 1 + 1 / 10) ∧
      ∃ᶠ N : ℕ in atTop, (Nat.nth Nat.Prime N : ℝ) / (N * Real.log N) ≤ 1 + 1 / 10 := by
  constructor
  · obtain ⟨D, -, h⟩ := exists_mul_window_normalizedGapMean_le
      (show (0 : ℝ) < 1 / 10 by norm_num)
    refine frequently_atTop.2 fun a => ?_
    obtain ⟨X, ⟨N, hN, hm⟩, haX⟩ := (h.and (eventually_ge_atTop a)).exists
    exact ⟨N, haX.trans (Finset.mem_Icc.1 hN).1, hm⟩
  · obtain ⟨D, -, h⟩ := exists_mul_window_nth_prime_div_le
      (show (0 : ℝ) < 1 / 10 by norm_num)
    refine frequently_atTop.2 fun a => ?_
    obtain ⟨X, ⟨N, hN, hm⟩, haX⟩ := (h.and (eventually_ge_atTop a)).exists
    exact ⟨N, haX.trans (Finset.mem_Icc.1 hN).1, hm⟩

end ErdosSwarm.Erdos5

#print axioms ErdosSwarm.Erdos5.exists_mul_window_nth_prime_div_le
#print axioms ErdosSwarm.Erdos5.exists_mul_window_normalizedGapMean_le
#print axioms ErdosSwarm.Erdos5.exists_mul_window_nth_prime_div_le_of_psi
#print axioms ErdosSwarm.Erdos5.exists_mul_window_normalizedGapMean_le_of_psi
