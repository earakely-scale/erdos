import ErdosSwarm

/-! # Endpoint and frequency checks for the multiplicative Chebyshev windows -/

open Filter Finset
open ErdosSwarm.Erdos5

example :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(∑ n ∈ Ioc 0 N, Chebyshev.psi n / ((n : ℝ) * (n + 1))) - Real.log N| ≤ C :=
  exists_abs_sum_psi_div_sub_log_le

example {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 < D ∧ ∀ X : ℕ, 1 ≤ X →
      (∃ n ∈ Ioc X (D * X), (1 - ε) * n ≤ Chebyshev.psi n) ∧
      (∃ n ∈ Ioc X (D * X), Chebyshev.psi n ≤ (1 + ε) * n) :=
  exists_mul_window_psi_bounds hε

example :
    ∃ D : ℕ, 1 < D ∧
      (∃ n ∈ Ioc 1 D, (1 - 1 / 10 : ℝ) * n ≤ Chebyshev.psi n) ∧
      (∃ n ∈ Ioc 1 D, Chebyshev.psi n ≤ (1 + 1 / 10 : ℝ) * n) := by
  obtain ⟨D, hD, h⟩ := exists_mul_window_psi_bounds (ε := 1 / 10) (by norm_num)
  exact ⟨D, hD, by simpa using h 1 le_rfl⟩

example {ε : ℝ} (hε : 0 < ε) :
    (∃ᶠ n : ℕ in atTop, (1 - ε) * n ≤ Chebyshev.psi n) ∧
    (∃ᶠ n : ℕ in atTop, Chebyshev.psi n ≤ (1 + ε) * n) := by
  obtain ⟨D, _, h⟩ := exists_mul_window_psi_bounds hε
  have freq {P : ℕ → Prop}
      (hP : ∀ X : ℕ, 1 ≤ X → ∃ n ∈ Ioc X (D * X), P n) : ∃ᶠ n in atTop, P n := by
    refine frequently_atTop.mpr fun a => ?_
    obtain ⟨n, hn, hp⟩ := hP (a + 1) (by omega)
    exact ⟨n, (Nat.le_succ a).trans (mem_Ioc.mp hn).1.le, hp⟩
  exact ⟨freq fun X hX => (h X hX).1, freq fun X hX => (h X hX).2⟩

#print axioms ErdosSwarm.Erdos5.exists_abs_sum_psi_div_sub_log_le
#print axioms ErdosSwarm.Erdos5.exists_mul_window_psi_bounds
