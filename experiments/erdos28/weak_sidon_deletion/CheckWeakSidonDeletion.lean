import ErdosSwarm

/-! # Weak Sidon deletion and the two prefix bounds for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm ErdosSwarm.Erdos28 Finset
open scoped Classical Pointwise

example {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    ∃ T ⊆ S, IsWeakSidon (T : Set ℕ) ∧
      S.card - T.card ≤ ∑ s ∈ range (2 * N), (strictSumCount S s - 1) :=
  exists_weakSidon_subset_of_strictSumCount hS

example (A : Set ℕ) (N : ℕ) :
    ∃ T ⊆ (range N).filter (· ∈ A), IsWeakSidon (T : Set ℕ) ∧
      2 * (prefixCount A N - T.card) ≤ ∑ s ∈ range (2 * N), (sumRep A s - 2) ∧
      4 * N + prefixCount A N ≤ (∑ s ∈ range (2 * N), sumRep A s) +
        2 * ((range (2 * N)).filter (· ∉ A + A)).card + 2 * T.card :=
  exists_weakSidon_subset_prefix_with_excess A N

example (A : Set ℕ) : IsWeakSidon (∅ : Set ℕ) ∧ prefixCount A 0 = 0 := by
  obtain ⟨T, hT, hweak, _, _⟩ := exists_weakSidon_subset_prefix_with_excess A 0
  have he : T = ∅ := by simpa using hT
  exact ⟨by simpa [he] using hweak, prefixCount_zero A⟩

private def three : Finset ℕ := {0, 1, 2}

-- The diagonal 1+1 meets the strict pair 0+2. The deletion budget is zero.
example : IsWeakSidon (three : Set ℕ) ∧ strictSumCount three 2 = 1 ∧
    sumRep (three : Set ℕ) 2 = 3 := by
  have hz : (∑ s ∈ range (2 * 3), (strictSumCount three s - 1)) = 0 := by decide
  obtain ⟨T, hT, hweak, hcost⟩ := exists_weakSidon_subset_of_strictSumCount
    (show three ⊆ range 3 by decide)
  rw [hz] at hcost
  have he : T = three := eq_of_subset_of_card_le hT (by omega)
  refine ⟨he ▸ hweak, by decide, ?_⟩
  rw [sumRep_eq_twice_strictSumCount]
  decide

private def four : Finset ℕ := {0, 1, 3, 4}

-- The strict pairs 0+4 and 1+3 force a deletion. Both prefix bounds are equalities.
example : ¬ IsWeakSidon (four : Set ℕ) ∧
    ∃ T ⊆ four, IsWeakSidon (T : Set ℕ) ∧ four.card - T.card = 1 ∧
      2 * (four.card - T.card) = (∑ s ∈ range 10, (sumRep (four : Set ℕ) s - 2)) ∧
      4 * 5 + prefixCount (four : Set ℕ) 5 = (∑ s ∈ range 10, sumRep (four : Set ℕ) s) +
        2 * ((range 10).filter (· ∉ (four : Set ℕ) + four)).card + 2 * T.card := by
  have hbad : ¬ IsWeakSidon (four : Set ℕ) := by
    intro h
    have he := h 0 (by decide) 4 (by decide) 1 (by decide) 3 (by decide)
      (by decide) (by decide) (by decide)
    omega
  have hbound : four ⊆ range 5 := by decide
  have hF : prefixCount (four : Set ℕ) 5 = four.card := by
    have hlt : (four : Set ℕ) ⊆ Set.Iio 5 := fun _ ha => mem_range.mp (hbound ha)
    rw [prefixCount, Set.inter_eq_self_of_subset_left hlt, Set.ncard_coe_finset]
  have hcounts : (∑ s ∈ range 10, (sumRep (four : Set ℕ) s - 2)) = 2 ∧
      (∑ s ∈ range 10, sumRep (four : Set ℕ) s) = 16 ∧
      ((range 10).filter (· ∉ (four : Set ℕ) + four)).card = 1 := by
    simp_rw [← sumRep_eq_zero_iff_not_mem_add, sumRep_eq_twice_strictSumCount]
    decide
  obtain ⟨T, hsub, hweak, hcost, _⟩ := exists_weakSidon_subset_prefix_with_excess (four : Set ℕ) 5
  have hT : T ⊆ four := by
    intro a ha
    have hp := hsub ha
    simp only [mem_filter] at hp
    exact hp.2
  rw [hF, show 2 * 5 = 10 by decide, hcounts.1] at hcost
  have hlt : T.card < four.card := by
    by_contra! hc
    exact hbad (eq_of_subset_of_card_le hT hc ▸ hweak)
  have hc : four.card = 4 := by decide
  refine ⟨hbad, T, hT, hweak, by omega, ?_, ?_⟩
  · rw [hcounts.1]
    omega
  · rw [hF, hcounts.2.1, hcounts.2.2]
    omega

#print axioms exists_weakSidon_subset_of_strictSumCount
#print axioms exists_weakSidon_subset_prefix_with_excess
