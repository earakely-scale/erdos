import FormalConjectures.ErdosProblems.«44»
import ErdosSwarm.Erdos30Lower

/-!
# Erdős Problem 44: Sidon sets of size `√N / 2` and `N ^ (1/3)` in `{1, …, N}`

FC states two textbook lower bounds for the largest Sidon subset of `{1, …, N}`:
`Erdos44.sidon_set_lower_bound` (size at least `√N / 2`) and
`Erdos44.greedy_sidon_construction` (size `k` with `N ≤ k ^ 3`).

Both follow from the accepted #30 bound `ErdosSwarm.Erdos30.le_two_mul_h_mul_succ`,
`N ≤ 2 h(N) (h(N) + 1)` (Ruzsa's cyclic Sidon set plus Bertrand's postulate), where `h N` is
FC's largest Sidon subset of `[1, N]`, attained by `ErdosSwarm.Erdos30.exists_eq_h`.
* For `N ≥ 1` we have `h N ≥ 1`, so `N ≤ 2h² + 2h ≤ 4h²`, i.e. `√N / 2 ≤ h N`.
* For `h N ≥ 3`, `2h(h + 1) ≤ h³`. Otherwise `N ≤ 3` (since `h 4 = 3`), and `h N ≥ 1`,
  `h N ≥ 2` once `N ≥ 2`, give `N ≤ (h N)³` directly.
-/

namespace ErdosSwarm.Erdos44

open ErdosSwarm.Erdos30

/-- For `N ≥ 1`, the largest Sidon subset of `[1, N]` has `h N` elements with `N ≤ 4 h(N)²`. -/
theorem le_four_mul_h_sq (N : ℕ) (hN : 1 ≤ N) :
    N ≤ 4 * _root_.Erdos30.h N ^ 2 := by
  have h1 := le_two_mul_h_mul_succ N
  have h2 := one_le_h N hN
  nlinarith

/-- `N ≤ h(N)³` for every `N ≥ 1`. -/
theorem le_h_cube (N : ℕ) (hN : 1 ≤ N) :
    N ≤ _root_.Erdos30.h N ^ 3 := by
  have h1 := le_two_mul_h_mul_succ N
  have h2 := one_le_h N hN
  by_cases h3 : 3 ≤ _root_.Erdos30.h N
  · have : 2 * _root_.Erdos30.h N * (_root_.Erdos30.h N + 1) ≤ _root_.Erdos30.h N ^ 3 := by
      nlinarith
    omega
  · have hN4 : N ≤ 3 := by
      by_contra! h4
      have := h_mono (show 4 ≤ N by omega)
      rw [h_four] at this
      omega
    rcases (show N = 1 ∨ 2 ≤ N by omega) with rfl | hN2
    · exact Nat.one_le_pow _ _ (by omega)
    · have := h_mono hN2
      rw [h_two] at this
      calc N ≤ 2 ^ 3 := by omega
        _ ≤ _ := Nat.pow_le_pow_left this 3

/-- **Sidon sets of size `√N / 2`**: FC's `Erdos44.sidon_set_lower_bound`. -/
theorem sidon_set_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ Real.sqrt N / 2 ≤ A.card := by
  obtain ⟨A, hA, hS, hcard⟩ := exists_eq_h N
  refine ⟨A, hA, hS, ?_⟩
  rw [hcard]
  have hle : (N : ℝ) ≤ 4 * (_root_.Erdos30.h N : ℝ) ^ 2 := by
    exact_mod_cast le_four_mul_h_sq N hN
  have hsq : Real.sqrt N ≤ 2 * _root_.Erdos30.h N := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  linarith

/-- **The greedy bound `N ≤ |A|³`**: FC's `Erdos44.greedy_sidon_construction`. -/
theorem greedy_sidon_construction (N : ℕ) (hN : 1 ≤ N) :
    ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3 := by
  obtain ⟨A, hA, hS, hcard⟩ := exists_eq_h N
  exact ⟨A, hA, hS, hcard ▸ le_h_cube N hN⟩

end ErdosSwarm.Erdos44
