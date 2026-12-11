import ErdosSwarm

/-!
# Check: Erdős #499, `erdos_499` (Marcus–Minc)

Run from the repository root, after the root `ErdosSwarm` is built:
`lake env lean -DwarningAsError=true experiments/erdos499/main/CheckErdos499Main.lean`

This file imports only the root. It checks that the Results entry has exactly FC's type and that
the literal FC statement follows from both exports. It also checks the two steps of the proof,
that the bound `n ^ (-n)` is attained by the uniform matrix (every diagonal), and that on
`!![1/4, 3/4; 3/4, 1/4]` the identity diagonal fails the bound while the swap diagonal meets it.
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos499.erdos_499 :=
  ErdosSwarm.Results.erdos_499

-- The same statement, written out token for token as in FC 499.lean:42-44.
section Literal

open Nat

namespace Erdos499

example :
    (∀ n, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),
      n ^ (- n : ℤ) ≤ ∏ i, M i (σ i)) :=
  ErdosSwarm.Erdos499.erdos_499

example :
    (∀ n, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),
      n ^ (- n : ℤ) ≤ ∏ i, M i (σ i)) :=
  ErdosSwarm.Results.erdos_499

end Erdos499

end Literal

section Steps

open Finset Matrix

-- Gibbs' inequality, entry by entry (also at `x = 0`, where `0 * log 0 = 0`).
example {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) : x - 1 / c - x * Real.log c ≤ x * Real.log x :=
  ErdosSwarm.Erdos499.sub_inv_sub_mul_log_le_mul_log hx hc

-- Summed over a doubly stochastic matrix.
example {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    -((n : ℝ) * Real.log n) ≤ ∑ i, ∑ j, M i j * Real.log (M i j) :=
  ErdosSwarm.Erdos499.neg_mul_log_le_sum_mul_log hn hM

-- The Birkhoff averaging step: a diagonal with positive entries and log-sum `≥ -(n log n)`.
example {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, 0 < M i (τ i)) ∧
      -((n : ℝ) * Real.log n) ≤ ∑ i, Real.log (M i (τ i)) :=
  ErdosSwarm.Erdos499.exists_perm_pos_neg_mul_log_le hn hM

end Steps

namespace CheckErdos499Main

open Finset Matrix

/-- The uniform `n × n` matrix with entries `1 / n`. -/
noncomputable def unif (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / n

theorem unif_mem {n : ℕ} (hn : 0 < n) : unif n ∈ doublyStochastic ℝ (Fin n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => by simp [unif], fun _ => ?_, fun _ => ?_⟩ <;>
    simp [unif, hn']

-- The bound is attained: every diagonal of the uniform matrix has product exactly `n ^ (-n)`.
example (n : ℕ) (σ : Equiv.Perm (Fin n)) : ∏ i, unif n i (σ i) = (n : ℝ) ^ (-(n : ℤ)) := by
  simp [unif, _root_.zpow_neg, zpow_natCast]

-- The theorem applied to the uniform `3 × 3` matrix: `3 ^ (-3) = 1 / 27`.
example : ∃ σ : Equiv.Perm (Fin 3), (1 / 27 : ℝ) ≤ ∏ i, unif 3 i (σ i) := by
  obtain ⟨σ, hσ⟩ := ErdosSwarm.Results.erdos_499 3 _ (unif_mem (by norm_num))
  exact ⟨σ, by norm_num at hσ ⊢; exact hσ⟩

/-- A non-uniform doubly stochastic `2 × 2` matrix. -/
theorem quarter_mem : !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4] ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · fin_cases j <;> norm_num [Fin.sum_univ_two]

-- Not every diagonal works: the identity diagonal has product `1/16 < 1/4 = 2 ^ (-2)`.
example : ∏ i, !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4] i ((1 : Equiv.Perm (Fin 2)) i) <
    (2 : ℝ) ^ (-(2 : ℤ)) := by
  norm_num [Fin.prod_univ_two]

-- The swap diagonal has product `9/16 ≥ 1/4`.
example : (2 : ℝ) ^ (-(2 : ℤ)) ≤
    ∏ i, !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4] i (Equiv.swap 0 1 i) := by
  norm_num [Fin.prod_univ_two]

-- The theorem on this matrix: some diagonal has product `≥ 1/4`.
example : ∃ σ : Equiv.Perm (Fin 2),
    (1 / 4 : ℝ) ≤ ∏ i, !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4] i (σ i) := by
  obtain ⟨σ, hσ⟩ := ErdosSwarm.Results.erdos_499 2 _ quarter_mem
  exact ⟨σ, by norm_num at hσ ⊢; exact hσ⟩

end CheckErdos499Main

/-- info: 'ErdosSwarm.Erdos499.erdos_499' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos499.erdos_499

/-- info: 'ErdosSwarm.Results.erdos_499' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_499

/-- info: 'ErdosSwarm.Erdos499.exists_perm_pos_neg_mul_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos499.exists_perm_pos_neg_mul_log_le

/-- info: 'ErdosSwarm.Erdos499.neg_mul_log_le_sum_mul_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos499.neg_mul_log_le_sum_mul_log
