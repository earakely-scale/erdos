import Mathlib
import FormalConjectures.ErdosProblems.«499»

/-!
# Erdős #499, Marcus–Ree: a positive diagonal of a doubly stochastic matrix with sum `≥ 1`

FC `Erdos499.erdos_499.variants.one_le`: for `n > 0` and a doubly stochastic real `n × n` matrix
`M`, some permutation `σ` has `M i (σ i) ≠ 0` for every `i` and `1 ≤ ∑ i, M i (σ i)`.

* Birkhoff (Mathlib `exists_eq_sum_perm_of_mem_doublyStochastic`): `M = ∑ τ, w τ • P τ` with
  `w ≥ 0`, `∑ τ, w τ = 1`, `P τ` the permutation matrix. So `M i j = ∑ τ with τ i = j, w τ`.
* Writing `D τ = ∑ i, M i (τ i)`, this gives `∑ τ, w τ * D τ = ∑ i, ∑ j, M i j ^ 2`.
* `M i j ^ 2 ≥ 2 * M i j / n - 1 / n ^ 2` (from `(M i j - 1 / n) ^ 2 ≥ 0`) and the row sums are
  `1`, so `∑ i, ∑ j, M i j ^ 2 ≥ 1 = ∑ τ, w τ`.
* Hence some `τ` with `w τ ≠ 0` has `1 ≤ D τ`. Its diagonal entries are positive, since
  `M i (τ i) ≥ w τ > 0`.
-/

open Finset Matrix

namespace ErdosSwarm.Erdos499

/-- The sum of the squared entries of a doubly stochastic `n × n` matrix, `n > 0`, is at least
`1`. -/
theorem one_le_sum_sq {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) : 1 ≤ ∑ i, ∑ j, M i j ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hrow : ∀ i, ∑ j, M i j = 1 := fun i => sum_row_of_mem_doublyStochastic hM i
  have key : ∀ i j, 2 / (n : ℝ) * M i j - 1 / (n : ℝ) ^ 2 ≤ M i j ^ 2 := by
    intro i j
    have h := sq_nonneg (M i j - 1 / n)
    have e : (M i j - 1 / n) ^ 2 = M i j ^ 2 - (2 / (n : ℝ) * M i j - 1 / (n : ℝ) ^ 2) := by ring
    linarith
  have hsum : ∑ i : Fin n, ∑ j : Fin n, (2 / (n : ℝ) * M i j - 1 / (n : ℝ) ^ 2) = 1 := by
    simp only [sum_sub_distrib, ← mul_sum, hrow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  calc (1 : ℝ) = ∑ i : Fin n, ∑ j : Fin n, (2 / (n : ℝ) * M i j - 1 / (n : ℝ) ^ 2) := hsum.symm
    _ ≤ ∑ i, ∑ j, M i j ^ 2 := sum_le_sum fun i _ => sum_le_sum fun j _ => key i j

/-- Marcus–Ree: a doubly stochastic `n × n` matrix, `n > 0`, has a permutation diagonal with all
entries positive and sum at least `1`. -/
theorem exists_perm_pos_one_le_sum {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, 0 < M i (σ i)) ∧ 1 ≤ ∑ i, M i (σ i) := by
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  have hentry : ∀ i j, M i j = ∑ τ : Equiv.Perm (Fin n), if τ i = j then w τ else 0 := by
    intro i j
    rw [← hwM]
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have hdiag : ∑ τ, w τ * ∑ i, M i (τ i) = ∑ i, ∑ j, M i j ^ 2 := by
    calc ∑ τ, w τ * ∑ i, M i (τ i) = ∑ i, ∑ τ, w τ * M i (τ i) := by
          simp_rw [mul_sum]
          exact sum_comm
      _ = ∑ i, ∑ j, M i j ^ 2 := by
          refine sum_congr rfl fun i _ => ?_
          have h1 : ∀ τ : Equiv.Perm (Fin n),
              w τ * M i (τ i) = ∑ j, (if τ i = j then w τ else 0) * M i j := by
            intro τ
            simp
          rw [sum_congr rfl fun τ _ => h1 τ, sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_mul, ← hentry, sq]
  obtain ⟨τ₀, -, hτ₀⟩ :=
    exists_ne_zero_of_sum_ne_zero (s := univ) (f := w) (by rw [hw1]; exact one_ne_zero)
  set S := univ.filter fun τ : Equiv.Perm (Fin n) => w τ ≠ 0 with hS
  have hSne : S.Nonempty := ⟨τ₀, by simp [hS, hτ₀]⟩
  have hle : ∑ τ ∈ S, w τ ≤ ∑ τ ∈ S, w τ * ∑ i, M i (τ i) := by
    rw [hS, sum_filter_of_ne fun τ _ h => h,
      sum_filter_of_ne fun τ _ h => left_ne_zero_of_mul h, hw1, hdiag]
    exact one_le_sum_sq hn hM
  obtain ⟨τ, hτS, hτ⟩ := exists_le_of_sum_le hSne hle
  have hτne : w τ ≠ 0 := by simpa [hS] using hτS
  have hpos : 0 < w τ := lt_of_le_of_ne (hw0 τ) hτne.symm
  refine ⟨τ, fun i => ?_, (le_mul_iff_one_le_right hpos).mp hτ⟩
  rw [hentry]
  calc 0 < w τ := hpos
    _ = if τ i = τ i then w τ else 0 := by simp
    _ ≤ ∑ σ : Equiv.Perm (Fin n), if σ i = τ i then w σ else 0 :=
        single_le_sum (f := fun σ : Equiv.Perm (Fin n) => if σ i = τ i then w σ else 0)
          (fun σ _ => by split_ifs <;> simp [hw0]) (mem_univ τ)

/-- FC `Erdos499.erdos_499.variants.one_le` (Marcus–Ree). -/
theorem erdos_499_variants_one_le : type_of% @_root_.Erdos499.erdos_499.variants.one_le := by
  intro n hn M hM
  obtain ⟨σ, hpos, hsum⟩ := exists_perm_pos_one_le_sum hn hM
  exact ⟨σ, fun i => (hpos i).ne', hsum⟩

end ErdosSwarm.Erdos499
