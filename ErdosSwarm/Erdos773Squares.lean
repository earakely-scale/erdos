import ErdosSwarm.Erdos530SidonPowTwo

/-!
# Erdős #773 — Equal sums of squares and cubes

The squares admit two distinct unordered pairs with sum 50, and the cubes
admit two with sum 1729. All the bases are positive.
-/

namespace ErdosSwarm

theorem not_isSidon_range_sq : ¬ IsSidon (Set.range fun n : ℕ => n ^ 2) := by
  intro h
  have hpair := h (1 ^ 2) ⟨1, rfl⟩ (5 ^ 2) ⟨5, rfl⟩
    (7 ^ 2) ⟨7, rfl⟩ (5 ^ 2) ⟨5, rfl⟩ (by norm_num)
  norm_num at hpair

theorem not_isSidon_range_cube : ¬ IsSidon (Set.range fun n : ℕ => n ^ 3) := by
  intro h
  have hpair := h (1 ^ 3) ⟨1, rfl⟩ (9 ^ 3) ⟨9, rfl⟩
    (12 ^ 3) ⟨12, rfl⟩ (10 ^ 3) ⟨10, rfl⟩ (by norm_num)
  norm_num at hpair

end ErdosSwarm
