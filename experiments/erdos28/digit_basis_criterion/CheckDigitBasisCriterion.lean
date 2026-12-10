import ErdosSwarm

/-! Checks of the digit-family criterion for Erdős problem 28. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset
open scoped Pointwise

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D) :
    (digitFamily q D + digitFamily q D)ᶜ.Finite ↔ ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r :=
  finite_compl_digitFamily_add_self_iff hq hD h0

example {q r : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hr : r < q) (hmiss : ¬ ∃ d ∈ D, ∃ e ∈ D, d + e = r) (k : ℕ) :
    (r + 1) * q ^ k - 1 ∉ digitFamily q D + digitFamily q D :=
  notMem_digitFamily_add_self_of_missing_digit hq hD h0 hr hmiss k

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hfin : (digitFamily q D + digitFamily q D)ᶜ.Finite) (B : ℕ) :
    {n | B < sumRep (digitFamily q D) n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily_of_cofinite hq hD h0 hfin B

section

local notation "A" => digitFamily 4 {0, 2, 3}

private theorem base_four_hole (k : ℕ) : 2 * 4 ^ k - 1 ∉ A + A :=
  notMem_digitFamily_add_self_of_missing_digit (r := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) k

example : 1 ∉ A + A ∧ 7 ∉ A + A ∧ 31 ∉ A + A :=
  ⟨base_four_hole 0, base_four_hole 1, base_four_hole 2⟩

example : ¬ (A + A)ᶜ.Finite := by
  intro hfin
  have hcover := (finite_compl_digitFamily_add_self_iff (by decide) (by decide) (by decide)).mp hfin
  exact (by decide : ¬ ∃ d ∈ ({0, 2, 3} : Finset ℕ), ∃ e ∈ ({0, 2, 3} : Finset ℕ),
    d + e = 1) (hcover 1 (by decide))

end

section

local notation "A" => digitFamily 3 {0, 1}

private theorem ternary_sumset_cofinite : (A + A)ᶜ.Finite :=
  (finite_compl_digitFamily_add_self_iff (by decide) (by decide) (by decide)).mpr (by decide)

example (B : ℕ) : {n | B < sumRep A n}.HasDensity 1 :=
  hasDensity_one_lt_sumRep_digitFamily_of_cofinite (by decide) (by decide) (by decide)
    ternary_sumset_cofinite B

end

#print axioms notMem_digitFamily_add_self_of_missing_digit
#print axioms finite_compl_digitFamily_add_self_iff
#print axioms hasDensity_one_lt_sumRep_digitFamily_of_cofinite
