import ErdosSwarm

/-! Root-import checks for the finite-difference covering argument in Erdős #5. -/

open ErdosSwarm.Erdos5

example {S : Set ℝ} {k : ℕ}
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) :
    ∃ (A : Finset ℝ) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ A, a ∈ Set.Icc 0 C) ∧ A.card ≤ k ∧
      ∀ x ≥ C, ∃ a ∈ A, x - a ∈ S :=
  exists_cover_of_finite_differences h

example : (type_of% @_root_.Erdos5.erdos_5.variants.merikoski) →
    (type_of% @_root_.Erdos5.erdos_5.variants.merikoski_bounded_gaps) :=
  bounded_gaps_of_merikoski

example : (type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) →
    (type_of% @_root_.Erdos5.erdos_5.variants.merikoski_bounded_gaps) :=
  bounded_gaps_of_banks_freiberg_maynard

example (h : ∀ β : Fin 4 → ℝ, Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), (_root_.Erdos5.limitPointSet ∩ Set.Icc T (T + C)).Nonempty :=
  bounded_gaps_of_merikoski h

example (h : ∀ β : Fin 9 → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
    ∃ i j, i < j ∧ β j - β i ∈ _root_.Erdos5.limitPointSet) :
    ∃ C ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ), (_root_.Erdos5.limitPointSet ∩ Set.Icc T (T + C)).Nonempty :=
  bounded_gaps_of_banks_freiberg_maynard h

private def testSet : Set ℝ := Set.Icc 0 1 ∪ Set.Ici 3

-- Either two consecutive entries are within one, or the endpoints are at least three apart.
private lemma four_differences (β : Fin 4 → ℝ) (hβ : Monotone β) :
    ∃ i j, i < j ∧ β j - β i ∈ testSet := by
  by_contra! h
  have hgt (i j : Fin 4) (hij : i < j) : 1 < β j - β i := by
    by_contra! hle
    exact h i j hij (Or.inl ⟨sub_nonneg.mpr (hβ hij.le), hle⟩)
  apply h 0 3 (by decide)
  apply Or.inr
  change 3 ≤ β 3 - β 0
  linarith [hgt 0 1 (by decide), hgt 1 2 (by decide), hgt 2 3 (by decide)]

example :
    ∃ (A : Finset ℝ) (C : ℝ), 0 ≤ C ∧ (∀ a ∈ A, a ∈ Set.Icc 0 C) ∧ A.card ≤ 3 ∧
      ∀ x ≥ C, ∃ a ∈ A, x - a ∈ testSet :=
  exists_cover_of_finite_differences (fun β _ hβ => four_differences β hβ)

-- Three points can avoid all differences in this same set.
example (i j : Fin 3) (hij : i < j) :
    ((5 / 4 : ℝ) * j.val - (5 / 4 : ℝ) * i.val) ∉ testSet := by
  fin_cases i <;> fin_cases j <;> norm_num [testSet] at *

#print axioms ErdosSwarm.Erdos5.card_le_of_spread
#print axioms ErdosSwarm.Erdos5.zero_mem_of_finite_differences
#print axioms ErdosSwarm.Erdos5.exists_cover_of_finite_differences
#print axioms ErdosSwarm.Erdos5.bounded_gaps_of_finite_differences
#print axioms ErdosSwarm.Erdos5.bounded_gaps_of_merikoski
#print axioms ErdosSwarm.Erdos5.bounded_gaps_of_banks_freiberg_maynard
