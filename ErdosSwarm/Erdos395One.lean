import Mathlib
import FormalConjectures.ErdosProblems.«395»

/-!
# Erdős #395: the radius `1` version fails

FC `Erdos395.erdos_395.variants.one` states that Erdős's original question, with `√2` replaced
by `1`, has a negative answer: there is no `c > 0` such that for every `n ≥ 1` and all unit
vectors `z₁, …, zₙ ∈ ℂ`, at least a `c / n` fraction of the sign patterns `ε ∈ {-1, 1}ⁿ` have
`|ε₁z₁ + ⋯ + εₙzₙ| ≤ 1`.

**Argument** (Carnielli–Carolino). Take `n = 2` and `z = (1, i)`. Every signed sum is
`ε₀ + ε₁ i` with `ε₀, ε₁ = ±1`, whose squared norm is `ε₀² + ε₁² = 2 > 1`. So no sign pattern
qualifies, `signedSumCount z 1 = 0` (`signedSumCount_one_I`), and `c / 2 ≤ 0` contradicts
`c > 0` (`one`).
-/

namespace ErdosSwarm.Erdos395

open _root_.Erdos395

/-- The unit vectors `(1, i)`. -/
noncomputable def zOneI : Fin 2 → ℂ := ![1, Complex.I]

theorem norm_zOneI (i : Fin 2) : ‖zOneI i‖ = 1 := by
  fin_cases i <;> simp [zOneI]

/-- For `ε₀, ε₁ = ±1`, the sum `ε₀ · 1 + ε₁ · i` has norm `√2 > 1`. -/
theorem one_lt_norm_sum {ε : Fin 2 → ℤ} (hε : ∀ i, ε i = -1 ∨ ε i = 1) :
    1 < ‖∑ i, (ε i : ℂ) * zOneI i‖ := by
  have h0 : ((ε 0 : ℝ)) ^ 2 = 1 := by rcases hε 0 with h | h <;> simp [h]
  have h1 : ((ε 1 : ℝ)) ^ 2 = 1 := by rcases hε 1 with h | h <;> simp [h]
  have hsq : ‖∑ i, (ε i : ℂ) * zOneI i‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq, Fin.sum_univ_two]
    simp [zOneI, Complex.normSq_apply]
    nlinarith [h0, h1]
  nlinarith [norm_nonneg (∑ i, (ε i : ℂ) * zOneI i)]

/-- No sign pattern brings `ε₀ + ε₁ i` into the closed unit disc. -/
theorem signedSumCount_one_I : signedSumCount zOneI 1 = 0 := by
  unfold signedSumCount
  convert Set.ncard_empty (Fin 2 → ℤ)
  ext ε
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
  exact fun hε ↦ one_lt_norm_sum hε

/-- FC `Erdos395.erdos_395.variants.one`: Erdős's original question, with radius `1`, has a
negative answer. -/
theorem one : ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → c / n ≤ (signedSumCount z 1 : ℝ) / 2 ^ n := by
  rintro ⟨c, hc, h⟩
  have h2 := h 2 (by norm_num) zOneI norm_zOneI
  rw [signedSumCount_one_I] at h2
  norm_num at h2
  linarith

end ErdosSwarm.Erdos395
