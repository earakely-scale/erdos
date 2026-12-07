import ErdosSwarm.Erdos311

/-!
# Basic bounds for the reciprocal-sum error in Erdős #311
-/

namespace ErdosSwarm.Erdos311

open Finset

theorem delta_pos (N : ℕ) : 0 < Erdos311.delta N := by
  have hL : (Icc 1 N).lcm id ≠ 0 := by simp [Finset.lcm_eq_zero_iff]
  exact (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL))).trans_le
    (delta_ge_inv_lcm N)

theorem delta_le_one (N : ℕ) : Erdos311.delta N ≤ 1 := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨_, _, _, h⟩ => h ▸ abs_nonneg _⟩
  · exact ⟨one_ne_zero, ∅, empty_subset _, by simp⟩

theorem delta_antitone : Antitone Erdos311.delta := by
  refine antitone_nat_of_succ_le fun N => ?_
  apply csInf_le_csInf
  · exact ⟨0, fun _ ⟨_, _, _, h⟩ => h ▸ abs_nonneg _⟩
  · exact ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩
  · rintro x ⟨hx, A, hA, h⟩
    exact ⟨hx, A, hA.trans (Icc_subset_Icc_right (Nat.le_succ N)), h⟩

end ErdosSwarm.Erdos311
