import FormalConjectures.ErdosProblems.«21»

/-!
# A binomial upper bound for Erdős problem 21

The `n`-subsets of a `(2 * n - 1)`-element set meet pairwise. Removing at most
`n - 1` points leaves room for another `n`-subset, so the family is Erdős–Lovász.
-/

namespace ErdosSwarm.Erdos21

/-- All `n`-subsets of the first `2 * n - 1` naturals form an Erdős–Lovász family. -/
theorem isErdosLovaszFamily_powersetCard (n : ℕ) (hn : 1 ≤ n) :
    Erdos21.IsErdosLovaszFamily n ((Finset.range (2 * n - 1)).powersetCard n) := by
  simp only [Erdos21.IsErdosLovaszFamily, Finset.mem_powersetCard]
  refine ⟨fun _ hA => hA.2, ?_, ?_⟩
  · rintro A ⟨hA, hcardA⟩ B ⟨hB, hcardB⟩
    apply Finset.inter_nonempty_of_card_lt_card_add_card hA hB
    rw [Finset.card_range, hcardA, hcardB]
    omega
  · intro S hS
    have hleft : n ≤ (Finset.range (2 * n - 1) \ S).card := by
      calc
        n ≤ (2 * n - 1) - S.card := by omega
        _ ≤ _ := by
          simpa only [Finset.card_range] using
            Finset.le_card_sdiff S (Finset.range (2 * n - 1))
    obtain ⟨A, hA, hcardA⟩ := Finset.exists_subset_card_eq hleft
    exact ⟨A, ⟨hA.trans Finset.sdiff_subset, hcardA⟩, Finset.disjoint_sdiff.mono_right hA⟩

/-- Counting the members of the complete family gives a binomial upper bound on `f n`. -/
theorem f_le_choose (n : ℕ) (hn : 1 ≤ n) : Erdos21.f n ≤ (2 * n - 1).choose n := by
  apply Nat.sInf_le
  refine ⟨_, isErdosLovaszFamily_powersetCard n hn, ?_⟩
  rw [Finset.card_powersetCard, Finset.card_range]

end ErdosSwarm.Erdos21
