import ErdosSwarm

/-! # Root-import checks for the union of sparse blocks in Erdős #955 -/

namespace CheckSparseBlocks

open ErdosSwarm.Erdos955 Finset
open scoped Classical

example : (⋃ _ : ℕ, ((∅ : Finset ℕ) : Set ℕ)).HasDensity 0 :=
  hasDensity_zero_iUnion_sparse_blocks (F := fun _ => ∅) (by simp)

private def blocks : ℕ → Finset ℕ
  | 0 | 1 => {4, 8}
  | 2 => {4}
  | 3 => ∅
  | k + 4 => {2 ^ (k + 4)}

private theorem blocks_sparse (k a : ℕ) (ha : a ∈ blocks k) :
    2 ^ k * (blocks k).card ≤ a := by
  match k with
  | 0 | 1 | 2 =>
    norm_num [blocks] at ha ⊢
    omega
  | 3 => exact (notMem_empty a ha).elim
  | k + 4 =>
    have heq : a = 2 ^ (k + 4) := by simpa [blocks] using ha
    simp [blocks, heq]

example : (⋃ k, (blocks k : Set ℕ)).HasDensity 0 :=
  hasDensity_zero_iUnion_sparse_blocks blocks_sparse

example : (range 8).filter (· ∈ ⋃ k, (blocks k : Set ℕ)) = {4} := by
  rw [filter_range_iUnion_sparse_blocks blocks_sparse]
  decide

example : (range 9).filter (· ∈ ⋃ k, (blocks k : Set ℕ)) = {4, 8} := by
  rw [filter_range_iUnion_sparse_blocks blocks_sparse]
  decide

#print axioms filter_range_iUnion_sparse_blocks
#print axioms hasDensity_zero_iUnion_sparse_blocks

end CheckSparseBlocks
