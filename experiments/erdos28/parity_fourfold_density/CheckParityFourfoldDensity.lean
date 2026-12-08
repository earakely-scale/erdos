import ErdosSwarm

/-! Root-import checks for fourfold sums within each parity class. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter
open scoped Pointwise

example (A : Set ℕ) :
    {a ∈ A | Even a} + {a ∈ A | Odd a} = (A + A) ∩ {s | Odd s} :=
  evenPart_add_oddPart A

example (A : Set ℕ) (h : (A + A)ᶜ.Finite) :
    ((A + A) ∩ {s | Odd s}).HasDensity (1 / 2) := by
  rw [← evenPart_add_oddPart]
  exact hasDensity_evenPart_add_oddPart_of_cofinite A h

example (A : Set ℕ) {M : ℕ} (hodd : 0 < ((A + A) ∩ {s | Odd s}).lowerDensity)
    (hcap : ∀ s, Even s → sumRep A s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Even a} s}.lowerDensity ∧
      0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Odd a} s}.lowerDensity :=
  lowerDensity_four_le_sumRep_parity_parts_pos A hodd hcap

example (A : Set ℕ) {M : ℕ} (hA : (A + A)ᶜ.Finite)
    (hcap : ∀ s, Even s → sumRep A s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Even a} s}.lowerDensity ∧
      0 < {s : ℕ | 4 ≤ sumRep {a ∈ A | Odd a} s}.lowerDensity :=
  lowerDensity_four_le_sumRep_parity_parts_pos_of_cofinite A hA hcap

private theorem range_eight_even_cap (s : ℕ) (heven : Even s) :
    sumRep (Finset.range 8) s ≤ 7 := by
  by_cases hs : s < 15
  · rw [sumRep_eq_twice_strictSumCount]
    have h : ∀ i : Fin 15, Even i.val →
        2 * strictSumCount (Finset.range 8) i.val +
          (if ∃ a ∈ Finset.range 8, 2 * a = i.val then 1 else 0) ≤ 7 := by decide
    exact h ⟨s, hs⟩ heven
  · by_contra! hlarge
    have hpos : 0 < sumRep (Finset.range 8) s := by omega
    rw [sumRep_def, Finset.card_pos] at hpos
    obtain ⟨⟨a, b⟩, hab⟩ := hpos
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_coe, Finset.mem_range] at hab
    omega

-- The even cap is seven, while the odd target seven has eight representations.
-- At six only the even class reaches four. At eight only the odd class does.
example :
    let A : Set ℕ := Finset.range 8
    let E := {a ∈ A | Even a}
    let O := {a ∈ A | Odd a}
    (∀ s, Even s → sumRep A s ≤ 7) ∧ 7 ∈ E + O ∧ sumRep A 7 = 8 ∧
      (sumRep E 6, sumRep O 6) = (4, 3) ∧ (sumRep E 8, sumRep O 8) = (3, 4) := by
  dsimp only
  refine ⟨range_eight_even_cap, ⟨0, ⟨by decide, by decide⟩, 7, ⟨by decide, by decide⟩, rfl⟩, ?_⟩
  have hE : {a ∈ (Finset.range 8 : Set ℕ) | Even a} = ↑((Finset.range 8).filter Even) := by
    ext a
    simp
  have hO : {a ∈ (Finset.range 8 : Set ℕ) | Odd a} = ↑((Finset.range 8).filter Odd) := by
    ext a
    simp
  rw [hE, hO]
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

#print axioms evenPart_add_oddPart
#print axioms hasDensity_evenPart_add_oddPart_of_cofinite
#print axioms div_sq_le_lowerDensity_four_le_sumRep_of_mass
#print axioms lowerDensity_four_le_sumRep_pos_of_add
#print axioms lowerDensity_four_le_sumRep_parity_parts_pos
#print axioms lowerDensity_four_le_sumRep_parity_parts_pos_of_cofinite
