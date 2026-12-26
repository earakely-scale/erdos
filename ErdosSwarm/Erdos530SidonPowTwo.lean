import ErdosSwarm.Erdos198

/-!
# Erdős #530 — Powers of two form a Sidon set

The powers of two start at one and double at each step, so the spacing
criterion from Erdős #198 applies.
-/

namespace ErdosSwarm

theorem isSidon_range_two_pow : IsSidon (Set.range fun i : ℕ => 2 ^ i) := by
  apply Erdos198.isSidon_of_two_mul_le
  · rintro _ ⟨i, rfl⟩
    exact pow_pos (by decide) i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have hij : i + 1 ≤ j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) hij

end ErdosSwarm
