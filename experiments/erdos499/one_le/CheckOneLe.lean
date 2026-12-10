import ErdosSwarm

/-!
# Check: Erdős #499, `erdos_499.variants.one_le` (Marcus–Ree)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos499/one_le/CheckOneLe.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos499.erdos_499.variants.one_le :=
  ErdosSwarm.Results.erdos_499_variants_one_le

-- The same statement, written out token for token as in FC 499.lean.
section Literal

open Nat

namespace Erdos499

example :
    ∀ n > 0, ∀ M ∈ doublyStochastic ℝ (Fin n), ∃ σ : Equiv.Perm (Fin n),
      (∀ i, M i (σ i) ≠ 0) ∧ 1 ≤ ∑ i, M i (σ i) :=
  ErdosSwarm.Results.erdos_499_variants_one_le

end Erdos499

end Literal

section Steps

open Finset Matrix

-- The squared entries of a doubly stochastic matrix sum to at least `1`.
example {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) : 1 ≤ ∑ i, ∑ j, M i j ^ 2 :=
  ErdosSwarm.Erdos499.one_le_sum_sq hn hM

-- The stronger form: the diagonal entries are positive.
example {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, 0 < M i (σ i)) ∧ 1 ≤ ∑ i, M i (σ i) :=
  ErdosSwarm.Erdos499.exists_perm_pos_one_le_sum hn hM

end Steps

section Cases

open Finset Matrix

/-- The uniform `n × n` matrix with entries `1 / n`. -/
noncomputable def uniform (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun _ _ => 1 / n

theorem uniform_mem {n : ℕ} (hn : 0 < n) : uniform n ∈ doublyStochastic ℝ (Fin n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => by simp [uniform], fun _ => ?_, fun _ => ?_⟩ <;>
    simp [uniform, hn']

-- The bound `1` is sharp: every diagonal of the uniform matrix sums to exactly `1`.
example {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : ∑ i, uniform n i (σ i) = 1 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [uniform, hn']

-- The theorem applied to the uniform `3 × 3` matrix.
example : ∃ σ : Equiv.Perm (Fin 3), (∀ i, uniform 3 i (σ i) ≠ 0) ∧
    1 ≤ ∑ i, uniform 3 i (σ i) :=
  ErdosSwarm.Results.erdos_499_variants_one_le 3 (by norm_num) _ (uniform_mem (by norm_num))

-- A non-uniform `2 × 2` example: `!![1/4, 3/4; 3/4, 1/4]` is doubly stochastic, and the
-- swap diagonal has sum `3/2 ≥ 1`.
example : !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4] ∈ doublyStochastic ℝ (Fin 2) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · fin_cases j <;> norm_num [Fin.sum_univ_two]

example : ∑ i, !![(1 / 4 : ℝ), 3 / 4; 3 / 4, 1 / 4] i (Equiv.swap 0 1 i) = 3 / 2 := by
  norm_num [Fin.sum_univ_two]

end Cases

/-- info: 'ErdosSwarm.Results.erdos_499_variants_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_499_variants_one_le
