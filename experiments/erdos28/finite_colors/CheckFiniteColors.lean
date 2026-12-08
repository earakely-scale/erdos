import ErdosSwarm

/-! Root-import checks for monochromatic representations in Erdős problem 28. -/

open AdditiveCombinatorics Filter ErdosSwarm.Erdos28
open scoped Pointwise

example {r : ℕ} (C : Fin r → Set ℕ) (h : ∀ i, ∀ᶠ n : ℕ in atTop, sumRep (C i) n ≤ 3) :
    ((⋃ i, C i) + (⋃ i, C i)).lowerDensity = 0 :=
  lowerDensity_iUnion_add_self_eq_zero_of_eventually_sumRep_le_three C h

example {r : ℕ} (C : Fin r → Set ℕ) (h : 0 < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) :
    ∃ i, ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep (C i) n :=
  exists_frequently_four_le_sumRep_of_pos_lowerDensity_iUnion C h

example (A : Set ℕ) (h : 0 < (A + A).lowerDensity) :
    ∃ᶠ n : ℕ in atTop, Even n ∧ 4 ≤ sumRep A n :=
  frequently_even_four_le_sumRep_of_pos_lowerDensity A h

example (A : Set ℕ) (h : (A + A)ᶜ.Finite) : ∃ᶠ n : ℕ in atTop, Even n ∧ 4 ≤ sumRep A n :=
  frequently_even_four_le_sumRep_of_cofinite A h

example (C : Fin 0 → Set ℕ) : ((⋃ i, C i) + (⋃ i, C i)).lowerDensity = 0 :=
  lowerDensity_iUnion_add_self_eq_zero_of_eventually_sumRep_le_three C fun i => Fin.elim0 i

-- For one color the family theorem recovers the original positive-density bound.
example (A : Set ℕ) (h : 0 < (A + A).lowerDensity) : ∃ᶠ n : ℕ in atTop, 4 ≤ sumRep A n := by
  obtain ⟨_, hn⟩ := exists_frequently_four_le_sumRep_of_pos_lowerDensity_iUnion
    (fun _ : Fin 1 => A) (by simpa only [Set.iUnion_const] using h)
  exact hn

-- Two arbitrary sets give a disjunction even when they overlap.
example (A B : Set ℕ) (h : 0 < ((A ∪ B) + (A ∪ B)).lowerDensity) :
    (∃ᶠ n : ℕ in atTop, 4 ≤ sumRep A n) ∨ (∃ᶠ n : ℕ in atTop, 4 ≤ sumRep B n) := by
  let C : Fin 2 → Set ℕ := ![A, B]
  have hUnion : (⋃ i, C i) = A ∪ B := by
    ext a
    simp [C, Fin.exists_fin_succ]
  obtain ⟨i, hi⟩ := exists_frequently_four_le_sumRep_of_pos_lowerDensity_iUnion C (by rwa [hUnion])
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

example : ∃ᶠ n : ℕ in atTop, Even n ∧ 4 ≤ sumRep digitalBasis n :=
  frequently_even_four_le_sumRep_of_cofinite digitalBasis (by simp [digitalBasis_add_self])

#print axioms lowerDensity_iUnion_add_self_eq_zero_of_eventually_sumRep_le_three
#print axioms exists_frequently_four_le_sumRep_of_pos_lowerDensity_iUnion
#print axioms frequently_even_four_le_sumRep_of_pos_lowerDensity
#print axioms frequently_even_four_le_sumRep_of_cofinite
