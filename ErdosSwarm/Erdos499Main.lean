import Mathlib
import FormalConjectures.ErdosProblems.«499»

/-!
# Erdős #499 (Marcus–Minc): a permutation diagonal with product at least `n ^ (-n)`

FC `Erdos499.erdos_499`: every doubly stochastic real `n × n` matrix `M` has a permutation `σ`
with `n ^ (-n) ≤ ∏ i, M i (σ i)`.

* Birkhoff (Mathlib `exists_eq_sum_perm_of_mem_doublyStochastic`): `M = ∑ τ, w τ • P τ` with
  `w ≥ 0`, `∑ τ, w τ = 1`, `P τ` the permutation matrix. So `M i j = ∑ τ with τ i = j, w τ`.
* Writing `L τ = ∑ i, log (M i (τ i))`, this gives `∑ τ, w τ * L τ = ∑ i, ∑ j, M i j * log (M i j)`.
* Gibbs, entry by entry: `x - 1 / n - x * log n ≤ x * log x` for `x ≥ 0` (from
  `log y ≥ 1 - 1 / y` at `y = n x`). The row sums are `1`, so
  `∑ i, ∑ j, M i j * log (M i j) ≥ -(n * log n) = ∑ τ, w τ * (-(n * log n))`.
* Hence some `τ` with `w τ ≠ 0` has `L τ ≥ -(n * log n)`. Its diagonal entries are positive,
  since `M i (τ i) ≥ w τ > 0`, so `∏ i, M i (τ i) = exp (L τ) ≥ n ^ (-n)`.

The bound is attained by the uniform matrix with entries `1 / n`.
-/

open Finset Matrix

namespace ErdosSwarm.Erdos499

/-- Gibbs' inequality, one term: for `x ≥ 0` and `c > 0`, `x - 1 / c - x * log c ≤ x * log x`. -/
theorem sub_inv_sub_mul_log_le_mul_log {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    x - 1 / c - x * Real.log c ≤ x * Real.log x := by
  rcases hx.eq_or_lt with rfl | hx
  · have : 0 < 1 / c := by positivity
    simp only [zero_sub, zero_mul, sub_zero, Real.log_zero, mul_zero]
    linarith
  · have h := Real.one_sub_inv_le_log_of_pos (mul_pos hc hx)
    rw [Real.log_mul hc.ne' hx.ne'] at h
    have h2 : x * (1 - (c * x)⁻¹) ≤ x * (Real.log c + Real.log x) :=
      mul_le_mul_of_nonneg_left h hx.le
    have h3 : x * (1 - (c * x)⁻¹) = x - 1 / c := by
      field_simp
    rw [mul_add, h3] at h2
    linarith

/-- The entries of a doubly stochastic `n × n` matrix, `n > 0`, satisfy
`∑ i, ∑ j, M i j * log (M i j) ≥ -(n * log n)`. -/
theorem neg_mul_log_le_sum_mul_log {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    -((n : ℝ) * Real.log n) ≤ ∑ i, ∑ j, M i j * Real.log (M i j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrow : ∀ i, ∑ j, M i j = 1 := fun i => sum_row_of_mem_doublyStochastic hM i
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (M i j - 1 / (n : ℝ) - M i j * Real.log n) =
      -((n : ℝ) * Real.log n) := by
    simp only [sum_sub_distrib, ← sum_mul, hrow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  rw [← hsum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sub_inv_sub_mul_log_le_mul_log (nonneg_of_mem_doublyStochastic hM) hn'

/-- Some permutation diagonal of a doubly stochastic `n × n` matrix, `n > 0`, has positive
entries whose logarithms sum to at least `-(n * log n)`. -/
theorem exists_perm_pos_neg_mul_log_le {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, 0 < M i (τ i)) ∧
      -((n : ℝ) * Real.log n) ≤ ∑ i, Real.log (M i (τ i)) := by
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hentry : ∀ i j, M i j = ∑ τ : Equiv.Perm (Fin n), if τ i = j then w τ else 0 := by
    intro i j
    rw [← hwM]
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hdiag : ∑ τ, w τ * ∑ i, Real.log (M i (τ i)) =
      ∑ i, ∑ j, M i j * Real.log (M i j) := by
    calc ∑ τ, w τ * ∑ i, Real.log (M i (τ i)) = ∑ i, ∑ τ, w τ * Real.log (M i (τ i)) := by
          simp_rw [mul_sum]
          exact sum_comm
      _ = ∑ i, ∑ j, M i j * Real.log (M i j) := by
          refine sum_congr rfl fun i _ => ?_
          have h1 : ∀ τ : Equiv.Perm (Fin n), w τ * Real.log (M i (τ i)) =
              ∑ j, (if τ i = j then w τ else 0) * Real.log (M i j) := by
            intro τ
            simp
          rw [sum_congr rfl fun τ _ => h1 τ, sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul, ← hentry]
  obtain ⟨τ₀, -, hτ₀⟩ :=
    exists_ne_zero_of_sum_ne_zero (s := univ) (f := w) (by rw [hw1]; exact one_ne_zero)
  set S := univ.filter fun τ : Equiv.Perm (Fin n) => w τ ≠ 0 with hS
  have hSne : S.Nonempty := ⟨τ₀, by simp [hS, hτ₀]⟩
  have hle : ∑ τ ∈ S, w τ * -((n : ℝ) * Real.log n) ≤
      ∑ τ ∈ S, w τ * ∑ i, Real.log (M i (τ i)) := by
    rw [← sum_mul, hS, sum_filter_of_ne fun τ _ h => h,
      sum_filter_of_ne fun τ _ h => left_ne_zero_of_mul h, hw1, one_mul, hdiag]
    exact neg_mul_log_le_sum_mul_log hn hM
  obtain ⟨τ, hτS, hτ⟩ := exists_le_of_sum_le hSne hle
  have hτne : w τ ≠ 0 := by simpa [hS] using hτS
  have hpos : 0 < w τ := lt_of_le_of_ne (hw0 τ) hτne.symm
  refine ⟨τ, fun i => ?_, le_of_mul_le_mul_left hτ hpos⟩
  rw [hentry]
  calc 0 < w τ := hpos
    _ = if τ i = τ i then w τ else 0 := by simp
    _ ≤ ∑ σ : Equiv.Perm (Fin n), if σ i = τ i then w σ else 0 :=
        single_le_sum (f := fun σ : Equiv.Perm (Fin n) => if σ i = τ i then w σ else 0)
          (fun σ _ => by split_ifs <;> simp [hw0]) (mem_univ τ)

/-- **Marcus–Minc** (FC `Erdos499.erdos_499`): every doubly stochastic `n × n` matrix has a
permutation diagonal with product at least `n ^ (-n)`. -/
theorem erdos_499 : type_of% @_root_.Erdos499.erdos_499 := by
  intro n M hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by simp⟩
  obtain ⟨τ, hpos, hlog⟩ := exists_perm_pos_neg_mul_log_le hn hM
  refine ⟨τ, ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_le_log_iff (zpow_pos hn' _) (prod_pos fun i _ => hpos i), Real.log_zpow,
    Real.log_prod fun i _ => (hpos i).ne']
  push_cast
  linarith

end ErdosSwarm.Erdos499
