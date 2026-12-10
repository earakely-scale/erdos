import ErdosSwarm

/-! # Collisions of disjoint summand sets for Erdős problem 28 -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Finset
open scoped Pointwise

-- The stated inequality for arbitrary finite disjoint `B, C ⊆ A` with all mixed sums below `X`.
example (A : Set ℕ) (B C : Finset ℕ) (hB : (B : Set ℕ) ⊆ A) (hC : (C : Set ℕ) ⊆ A)
    (hBC : Disjoint B C) (X : ℕ) (hX : ∀ b ∈ B, ∀ c ∈ C, b + c < X) :
    2 * (B.card * C.card - (B + C).card) ≤ ∑ s ∈ Finset.range X, (sumRep A s - 2 : ℕ) :=
  two_mul_card_mul_sub_card_add_le_surplus hB hC hBC hX

-- Empty summand sets are allowed, with any cutoff, including `X = 0`.
example (A : Set ℕ) (C : Finset ℕ) (hC : (C : Set ℕ) ⊆ A) (X : ℕ) :
    2 * ((∅ : Finset ℕ).card * C.card - ((∅ : Finset ℕ) + C).card) ≤
      ∑ s ∈ range X, (sumRep A s - 2) :=
  two_mul_card_mul_sub_card_add_le_surplus (by simp) hC (disjoint_empty_left C) (by simp)

example (A : Set ℕ) :
    2 * ((∅ : Finset ℕ).card * (∅ : Finset ℕ).card - ((∅ : Finset ℕ) + ∅).card) ≤
      ∑ s ∈ range 0, (sumRep A s - 2) :=
  two_mul_card_mul_sub_card_add_le_surplus (by simp) (by simp) (disjoint_empty_left _) (by simp)

-- Equality with a positive deficit: `B = {0, 1}`, `C = {3, 4}`, `A = B ∪ C`, `X = 6`.

private def B₀ : Finset ℕ := {0, 1}
private def C₀ : Finset ℕ := {3, 4}
private def A₀ : Finset ℕ := {0, 1, 3, 4}

example : A₀ = B₀ ∪ C₀ := by decide

-- Four mixed pairs, three distinct sums: the one collision is 0 + 4 = 1 + 3.
example : B₀ + C₀ = {3, 4, 5} ∧ B₀.card * C₀.card = 4 := by decide

-- The representation counts at 0, …, 5 are 1, 2, 1, 2, 4, 2. Only the target 4 has surplus.
private theorem sumRep_A₀ :
    sumRep (A₀ : Set ℕ) 0 = 1 ∧ sumRep (A₀ : Set ℕ) 1 = 2 ∧ sumRep (A₀ : Set ℕ) 2 = 1 ∧
      sumRep (A₀ : Set ℕ) 3 = 2 ∧ sumRep (A₀ : Set ℕ) 4 = 4 ∧ sumRep (A₀ : Set ℕ) 5 = 2 := by
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

private theorem surplus_A₀ : ∑ s ∈ range 6, (sumRep (A₀ : Set ℕ) s - 2) = 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := sumRep_A₀
  simp only [sum_range_succ, sum_range_zero, h0, h1, h2, h3, h4, h5]

-- The hypotheses hold and both sides equal 2.
example : 2 * (B₀.card * C₀.card - (B₀ + C₀).card) = 2 ∧
    ∑ s ∈ range 6, (sumRep (A₀ : Set ℕ) s - 2) = 2 ∧
    2 * (B₀.card * C₀.card - (B₀ + C₀).card) ≤ ∑ s ∈ range 6, (sumRep (A₀ : Set ℕ) s - 2) :=
  ⟨by decide, surplus_A₀, two_mul_card_mul_sub_card_add_le_surplus
    (coe_subset.mpr (by decide)) (coe_subset.mpr (by decide)) (by decide) (by decide)⟩

-- The first-moment form is also an equality here: 2·6 + 2 = 12 + 2·0 + 2.
example : 2 * 6 + 2 * (B₀.card * C₀.card - (B₀ + C₀).card) = 14 ∧
    (∑ s ∈ range 6, sumRep (A₀ : Set ℕ) s) +
      2 * ((range 6).filter (fun s => sumRep (A₀ : Set ℕ) s = 0)).card +
        ((range 6).filter (fun s => sumRep (A₀ : Set ℕ) s = 1)).card = 14 := by
  refine ⟨by decide, ?_⟩
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

example : 2 * 6 + 2 * (B₀.card * C₀.card - (B₀ + C₀).card) ≤
    (∑ s ∈ range 6, sumRep (A₀ : Set ℕ) s) +
      2 * ((range 6).filter (fun s => sumRep (A₀ : Set ℕ) s = 0)).card +
        ((range 6).filter (fun s => sumRep (A₀ : Set ℕ) s = 1)).card :=
  two_mul_add_two_mul_collisions_le
    (coe_subset.mpr (by decide)) (coe_subset.mpr (by decide)) (by decide) (by decide)

-- Disjointness matters: `B = C = {0, 1}`, `A = {0, 1}`, `X = 3`.

private def P₀ : Finset ℕ := {0, 1}

-- The deficit is 4 − 3 = 1, but the counts 1, 2, 1 at 0, 1, 2 have no surplus at all.
example : 2 * (P₀.card * P₀.card - (P₀ + P₀).card) = 2 ∧
    ∑ s ∈ range 3, (sumRep (P₀ : Set ℕ) s - 2) = 0 := by
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

-- So the bound fails without disjointness, although every other hypothesis holds.
example : ¬ ∀ (A : Set ℕ) (B C : Finset ℕ), (B : Set ℕ) ⊆ A → (C : Set ℕ) ⊆ A →
    ∀ X : ℕ, (∀ b ∈ B, ∀ c ∈ C, b + c < X) →
      2 * (B.card * C.card - (B + C).card) ≤ ∑ s ∈ range X, (sumRep A s - 2) := by
  intro h
  have hP := h (P₀ : Set ℕ) P₀ P₀ subset_rfl subset_rfl 3 (by decide)
  revert hP
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

example : ¬ Disjoint P₀ P₀ := by decide

/--
info: 'ErdosSwarm.Erdos28.two_mul_card_mul_sub_card_add_le_surplus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_card_mul_sub_card_add_le_surplus

/--
info: 'ErdosSwarm.Erdos28.two_mul_add_two_mul_collisions_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_add_two_mul_collisions_le
