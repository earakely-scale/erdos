import ErdosSwarm

/-! Root-import checks for the density of monochromatic fourfold sums. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28
open scoped Pointwise

example {r M : ℕ} (C : Fin r → Set ℕ) {d c : ℝ}
    (hd : d < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity) (m : ℕ) (hc : 0 ≤ c)
    (hgap : 2 * (r : ℝ) * 4 ^ m * c + 4 * (r : ℝ) ^ 2 < ((m : ℝ) + 1) * d)
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hcap : ∀ i s, sumRep (C i) s ≤ M) :
    c / ((r : ℝ) * (M : ℝ) ^ 2) ≤ {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s}.lowerDensity :=
  div_le_lowerDensity_exists_four_le_sumRep C hd m hc hgap hr hM hcap

example {r M : ℕ} (C : Fin r → Set ℕ) (h : 0 < ((⋃ i, C i) + (⋃ i, C i)).lowerDensity)
    (hcap : ∀ i s, sumRep (C i) s ≤ M) :
    0 < {s : ℕ | ∃ i, 4 ≤ sumRep (C i) s}.lowerDensity :=
  lowerDensity_exists_four_le_sumRep_pos C h hcap

-- In one color with m = 4, the scale inequality reads 4 + 1/2 < 5 · 19/20.
example (A : Set ℕ) {M : ℕ} (hd : 19 / 20 < (A + A).lowerDensity)
    (hM : 0 < M) (hcap : ∀ s, sumRep A s ≤ M) :
    (1 / 1024 : ℝ) / (M : ℝ) ^ 2 ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  have h := div_le_lowerDensity_exists_four_le_sumRep (fun _ : Fin 1 => A)
    (d := 19 / 20) (by simpa only [Set.iUnion_const] using hd) 4 (c := 1 / 1024)
    (by norm_num) (by norm_num) (by decide) hM (fun _ => hcap)
  simpa using h

-- The target 3 contributes 16 in each color. The finite bound is sharp at X = 4.
example :
    let S : Finset ℕ := {0, 1, 2, 3}
    let C : Fin 2 → Set ℕ := fun _ => S
    (∑ i, fourfoldSquareMass (C i) 4) = 32 ∧
      ((Finset.range 4).filter fun s => ∃ i, 4 ≤ sumRep (C i) s).card = 1 := by
  dsimp only
  rw [Fin.sum_univ_two]
  unfold fourfoldSquareMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

example (A B : Set ℕ) {M : ℕ} (h : 0 < ((A ∪ B) + (A ∪ B)).lowerDensity)
    (ha : ∀ s, sumRep A s ≤ M) (hb : ∀ s, sumRep B s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep A s ∨ 4 ≤ sumRep B s}.lowerDensity := by
  let C : Fin 2 → Set ℕ := ![A, B]
  have hUnion : (⋃ i, C i) = A ∪ B := by ext s; simp [C, Fin.exists_fin_succ]
  have hcap (i : Fin 2) : ∀ s, sumRep (C i) s ≤ M := by
    fin_cases i
    · exact ha
    · exact hb
  simpa only [Fin.exists_fin_two, show C 0 = A from rfl, show C 1 = B from rfl] using
    lowerDensity_exists_four_le_sumRep_pos C (by rwa [hUnion]) hcap

example (A : Set ℕ) (h : 0 < (A + A).lowerDensity) (hcap : ∃ M : ℕ, ∀ s, sumRep A s ≤ M) :
    0 < {s : ℕ | Even s ∧ 4 ≤ sumRep A s}.lowerDensity := by
  obtain ⟨M, hM⟩ := hcap
  exact lowerDensity_even_four_le_sumRep_pos A h hM

example (A : Set ℕ) (h : (A + A)ᶜ.Finite) (hcap : ∃ M : ℕ, ∀ s, sumRep A s ≤ M) :
    0 < {s : ℕ | Even s ∧ 4 ≤ sumRep A s}.lowerDensity := by
  obtain ⟨M, hM⟩ := hcap
  exact lowerDensity_even_four_le_sumRep_pos_of_cofinite A h hM

#print axioms sum_fourfoldSquareMass_le_mul_prefixCount
#print axioms div_le_lowerDensity_exists_four_le_sumRep
#print axioms lowerDensity_exists_four_le_sumRep_pos
#print axioms exists_parity_classes_sumRep
#print axioms lowerDensity_eq_one_of_finite_compl
#print axioms lowerDensity_even_four_le_sumRep_pos
#print axioms lowerDensity_even_four_le_sumRep_pos_of_cofinite
