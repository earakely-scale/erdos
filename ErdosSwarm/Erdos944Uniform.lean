import ErdosSwarm.Erdos944Blocks
import ErdosSwarm.Erdos944Square

/-!
# A uniform chromatic cutoff for Erdős #944

This module gives a Lean-checked proof of the `IsErdos944` conclusion of the theorem
labelled `uniform` in `experiments/erdos944/large-k/large-k.tex`. Square tiles of side
`r + 1` supply every block used in the gluing argument. The same cutoff `k ≥ 28` works
for every `r ≥ 1`, and the block sums also give nine smaller chromatic numbers.
-/

open Erdos944 SimpleGraph

universe u

namespace ErdosSwarm.Erdos944.LargeK

/-- An `a` by `b` array of square tiles realizes the block with tile count `a * b`. -/
theorem realizable_square {s a b : ℕ} (hs : 2 ≤ s) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Realizable (s ^ 2) (a * b) (s - 1) :=
  ⟨SquareSite s a b, inferInstance, squareGraph s a b, squareGraph_hyp944 hs ha hb⟩

/-- For each listed chromatic number or any `k ≥ 28`, there is a finite vertex-critical
graph whose chromatic number stays `k` after deleting at most `r` edges. -/
theorem isErdos944_uniform (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 28 ≤ k ∨ k ∈ ({10, 13, 16, 17, 19, 21, 22, 25, 26} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r := by
  refine isErdos944_of_square_blocks.{u} ?_ r hr k hk
  intro t ht a ha b hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  exact realizable_square (s := t + 1) (Nat.succ_le_succ ht) (by omega) (by omega)

end ErdosSwarm.Erdos944.LargeK
