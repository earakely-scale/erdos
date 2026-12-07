import FormalConjectures.ErdosProblems.«349»

/-! # Binary expansion for Erdős problem 349 -/

namespace ErdosSwarm.Erdos349

/-- The positions of the set bits of `k` witness its expansion in distinct powers of two. -/
theorem exists_sum_two_pow (k : ℕ) :
    ∃ E : Finset ℕ, k = ∑ i ∈ E, 2 ^ i := by
  refine ⟨k.bitIndices.toFinset, ?_⟩
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]

end ErdosSwarm.Erdos349
