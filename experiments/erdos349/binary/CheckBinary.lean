import ErdosSwarm

/-! # Root-import checks for the binary expansion in Erdős problem 349 -/

open ErdosSwarm.Results

example : type_of% @_root_.Erdos349.exists_finsetSum_two_pow :=
  erdos_349_exists_finsetSum_two_pow

example (k : ℕ) :
    ∃ E : Finset ℕ, k = ∑ i ∈ E, 2 ^ i :=
  erdos_349_exists_finsetSum_two_pow k

example : ∃ E : Finset ℕ, 0 = ∑ i ∈ E, 2 ^ i ∧ E = ∅ := by
  obtain ⟨E, hE⟩ := erdos_349_exists_finsetSum_two_pow 0
  refine ⟨E, hE, Finset.geomSum_injective (n := 2) le_rfl ?_⟩
  exact hE.symm.trans (by decide)

example : ∃ E : Finset ℕ, 13 = ∑ i ∈ E, 2 ^ i ∧ E = {0, 2, 3} := by
  obtain ⟨E, hE⟩ := erdos_349_exists_finsetSum_two_pow 13
  refine ⟨E, hE, Finset.geomSum_injective (n := 2) le_rfl ?_⟩
  exact hE.symm.trans (by decide)

#print axioms ErdosSwarm.Results.erdos_349_exists_finsetSum_two_pow
