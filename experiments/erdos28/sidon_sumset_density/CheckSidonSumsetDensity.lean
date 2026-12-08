import ErdosSwarm

/-! Root-import checks for the Sidon sumset density bounds in problems 28 and 329. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28
open Erdos329 (sidonUpperDensity)
open scoped Pointwise

example {A : Set ℕ} (hA : IsSidon A) :
    sidonUpperDensity A ^ 2 / 4 ≤ (A + A).upperDensity ∧
      (A + A).upperDensity ≤ sidonUpperDensity A ^ 2 / 2 :=
  ⟨sidonUpperDensity_sq_div_four_le_upperDensity_add_self hA,
    upperDensity_add_self_le_sidonUpperDensity_sq_div_two hA⟩

example {A : Set ℕ} (hA : IsSidon A) (d : ℝ) :
    (A + A).HasDensity d ↔ d = 0 ∧ sidonUpperDensity A = 0 :=
  hasDensity_add_self_iff_of_isSidon hA d

example {A : Set ℕ} (hA : IsSidon A) :
    (A + A).HasDensity 0 ↔ sidonUpperDensity A = 0 := by
  simpa using hasDensity_add_self_iff_of_isSidon hA 0

example {A : Set ℕ} (hA : IsSidon A) (hD : 0 < sidonUpperDensity A) :
    ∀ d : ℝ, ¬ (A + A).HasDensity d := by
  intro d hd
  exact hD.ne' ((hasDensity_add_self_iff_of_isSidon hA d).mp hd).2

example {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) :
    ∃ A : Set ℕ, (S : Set ℕ) ⊆ A ∧ A.Infinite ∧ IsSidon A ∧
      1 / 8 ≤ (A + A).upperDensity ∧ (A + A).lowerDensity = 0 ∧ ∀ n, sumRep A n ≤ 2 :=
  exists_infinite_sidon_superset_one_eighth_le_sumset_upperDensity hS

-- Both comparisons are equalities for the empty Sidon set.
example : sidonUpperDensity (∅ : Set ℕ) = 0 ∧ ((∅ : Set ℕ) + ∅).upperDensity = 0 := by
  constructor
  · simp [sidonUpperDensity, Erdos329.sqrtPartialDensity]
  · simpa [Set.upperDensity] using
      (Nat.hasDensity_zero_of_finite (Set.finite_empty (α := ℕ))).limsup_eq

-- The extension retains zero as well as the positive seed point.
example : ∃ A : Set ℕ, 0 ∈ A ∧ 3 ∈ A ∧ A.Infinite ∧ IsSidon A ∧
    1 / 8 ≤ (A + A).upperDensity ∧ (A + A).lowerDensity = 0 ∧ ∀ n, sumRep A n ≤ 2 := by
  let S : Finset ℕ := {0, 3}
  have hS : IsSidon (S : Set ℕ) := by
    intro a ha b hb c hc d hd hsum
    simp [S] at ha hb hc hd
    omega
  obtain ⟨A, hsub, hA⟩ := exists_infinite_sidon_superset_one_eighth_le_sumset_upperDensity hS
  exact ⟨A, hsub (by simp [S]), hsub (by simp [S]), hA⟩

#print axioms sidonUpperDensity_sq_div_four_le_upperDensity_add_self
#print axioms upperDensity_add_self_le_sidonUpperDensity_sq_div_two
#print axioms hasDensity_add_self_iff_of_isSidon
#print axioms exists_infinite_sidon_superset_one_eighth_le_sumset_upperDensity
