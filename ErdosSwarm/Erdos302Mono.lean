import ErdosSwarm.Erdos302Cambie

/-!
# Monotonicity and growth of the extremal function for Erdős #302
-/

open Filter Erdos302

namespace ErdosSwarm.Erdos302Mono

/-- An admissible subset of the first `N` positive integers has at most `N` elements. -/
theorem maxNoTriple_le_self (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) (N : ℕ) :
    f N ≤ N := by
  obtain ⟨A, hA, _, hcard⟩ := (hf N).1
  simpa [← hcard, Nat.card_Icc] using Finset.card_le_card hA

/-- Enlarging the interval preserves each admissible set, so its maximum size is monotone. -/
theorem monotone_maxNoTriple (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Monotone f := by
  intro M N hMN
  obtain ⟨A, hA, hT, hcard⟩ := (hf M).1
  exact (hf N).2 ⟨A, hA.trans (Finset.Icc_subset_Icc_right hMN), hT, hcard⟩

/-- Cambie's lower bound forces the maximum size to tend to infinity. -/
theorem tendsto_maxNoTriple (f : ℕ → ℕ) (hf : ∀ N, IsMaxNoTripleCard N (f N)) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun m => ⟨2 * m, fun N hN => ?_⟩
  have h : 5 * N ≤ 8 * f N := by exact_mod_cast ErdosSwarm.Erdos302.five_le f hf N
  omega

end ErdosSwarm.Erdos302Mono
