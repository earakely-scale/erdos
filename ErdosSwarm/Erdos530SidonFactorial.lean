import ErdosSwarm.Erdos530SidonPowTwo

/-!
# Erdős #530 — The factorials form a Sidon set

The range contains the common value of `0!` and `1!` just once. From `1!` onward
each factorial is at least twice the previous one, so the spacing criterion
from Erdős #198 applies.
-/

namespace ErdosSwarm

theorem isSidon_range_factorial : IsSidon (Set.range Nat.factorial) := by
  apply Erdos198.isSidon_of_two_mul_le
  · rintro _ ⟨n, rfl⟩
    exact Nat.factorial_pos n
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact h
    · have hmn : m + 1 ≤ n := (Nat.factorial_lt hm).mp h
      calc
        2 * m.factorial ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (Nat.succ_le_succ hm)
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm
        _ ≤ n.factorial := Nat.factorial_le hmn

end ErdosSwarm
