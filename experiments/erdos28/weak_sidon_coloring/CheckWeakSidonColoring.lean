import ErdosSwarm

/-! # Simultaneous weak Sidon coloring bounds for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm ErdosSwarm.Erdos28 Finset
open scoped Classical

example (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ C : Fin q → Finset ℕ, (∀ i, C i ⊆ S) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ (∀ i, IsWeakSidon (C i : Set ℕ)) ∧
      ∀ N : ℕ, 2 * q * ((S ∩ Icc 1 N).card - ∑ i, (C i ∩ Icc 1 N).card) ≤
        ∑ s ∈ range (2 * N + 1), (sumRep (S : Set ℕ) s - 2) :=
  exists_weakSidon_coloring_prefix S hq

-- At the empty positive prefix both sides vanish, including when 0 belongs to S.
example (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ C : Fin q → Finset ℕ, (∀ i, IsWeakSidon (C i : Set ℕ)) ∧
      2 * q * ((S ∩ Icc 1 0).card - ∑ i, (C i ∩ Icc 1 0).card) =
        ∑ s ∈ range 1, (sumRep (S : Set ℕ) s - 2) := by
  obtain ⟨C, _, _, hw, _⟩ := exists_weakSidon_coloring_prefix S hq
  have hz (A : Set ℕ) : sumRep A 0 ≤ 1 := by
    rw [sumRep_def]
    exact (card_filter_le ..).trans (by simp)
  exact ⟨C, hw, by simp [Nat.sub_eq_zero_of_le ((hz S).trans (by decide : 1 ≤ 2)), -sumRep_def]⟩

private def four : Finset ℕ := {0, 1, 3, 4}

-- The two strict pairs at sum 4 cost two ordered representations. At two
-- colors that budget forces complete coverage of the positive prefix.
example : ∃ C : Fin 2 → Finset ℕ, (∀ i, C i ⊆ four) ∧
    Disjoint (C 0) (C 1) ∧ (∀ i, IsWeakSidon (C i : Set ℕ)) ∧
    (C 0 ∩ Icc 1 4) ∪ (C 1 ∩ Icc 1 4) = four ∩ Icc 1 4 := by
  obtain ⟨C, hS, hd, hw, h⟩ := exists_weakSidon_coloring_prefix four (q := 2) (by decide)
  have hcost : (∑ s ∈ range (2 * 4 + 1), (sumRep (four : Set ℕ) s - 2)) = 2 := by
    simp_rw [sumRep_eq_twice_strictSumCount]
    decide
  have h4 := h 4
  rw [hcost, Fin.sum_univ_two] at h4
  have hdis := hd (by decide : (0 : Fin 2) ≠ 1)
  refine ⟨C, hS, hdis, hw, eq_of_subset_of_card_le
    (union_subset (inter_subset_inter_right (hS 0)) (inter_subset_inter_right (hS 1))) ?_⟩
  rw [card_union_of_disjoint (hdis.mono inter_subset_left inter_subset_left)]
  omega

-- Translating the same strict collision into the positive prefix makes the
-- loss sharp for one color. The pairs 1+5 and 2+4 force a deletion.
private def shifted : Finset ℕ := {1, 2, 4, 5}

example : ∃ T ⊆ shifted, IsWeakSidon (T : Set ℕ) ∧ shifted.card - T.card = 1 := by
  obtain ⟨C, hS, _, hw, h⟩ := exists_weakSidon_coloring_prefix shifted (q := 1) (by decide)
  have hcost : (∑ s ∈ range (2 * 5 + 1), (sumRep (shifted : Set ℕ) s - 2)) = 2 := by
    simp_rw [sumRep_eq_twice_strictSumCount]
    decide
  have hs : shifted ⊆ Icc 1 5 := by decide
  have h5 := h 5
  rw [hcost, Fin.sum_univ_one, inter_eq_left.mpr hs, inter_eq_left.mpr ((hS 0).trans hs)] at h5
  have hlt : (C 0).card < shifted.card := by
    by_contra! hle
    have he := eq_of_subset_of_card_le (hS 0) hle
    have hweak : IsWeakSidon (shifted : Set ℕ) := he ▸ hw 0
    have := hweak 1 (by decide) 5 (by decide) 2 (by decide) 4 (by decide)
      (by decide) (by decide) (by decide)
    omega
  exact ⟨C 0, hS 0, hw 0, by omega⟩

#print axioms exists_weakSidon_coloring_prefix
