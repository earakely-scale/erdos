import FormalConjectures.ErdosProblems.«30»

/-! # Counting sums of finite Sidon sets -/

open scoped Pointwise

namespace ErdosSwarm

/-- The unordered sums of a Sidon set in `Finset.range n` occupy distinct slots in
`Finset.range (2 * n)`. -/
theorem sidon_card_mul_succ_div_two_le {S : Finset ℕ} {n : ℕ}
    (hS : IsSidon (S : Set ℕ)) (hSn : S ⊆ Finset.range n) :
    S.card * (S.card + 1) / 2 ≤ 2 * n := by
  rw [← _root_.Erdos30.erdos_30.variants.distinct_sums_card S hS]
  have hsum : S + S ⊆ Finset.range (2 * n) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    have han := Finset.mem_range.mp (hSn ha)
    have hbn := Finset.mem_range.mp (hSn hb)
    exact Finset.mem_range.mpr (by omega)
  simpa only [Finset.card_range] using Finset.card_le_card hsum

end ErdosSwarm
