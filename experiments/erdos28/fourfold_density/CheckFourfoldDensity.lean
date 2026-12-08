import ErdosSwarm

/-!
# Fourfold sums in sumsets of positive lower density

The finite sum in the first example expands the square-mass definition.
At lower density above one half, twenty four-adic steps give the denominator
`4^21 = 4398046511104`.
-/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

example (A : Set ℕ) {d : ℝ} (hd : d ∈ Set.Ioo 0 (A + A).lowerDensity)
    (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * d) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * 4 ^ m) ≤
      ((∑ s ∈ (range X).filter (fun s => 4 ≤ sumRep A s), sumRep A s ^ 2 : ℕ) : ℝ) :=
  eventually_le_fourfoldSquareMass_of_lt_lowerDensity A hd.2 m hm

example (A : Set ℕ) {d : ℝ} (hd : d ∈ Set.Ioo 0 (A + A).lowerDensity)
    (m : ℕ) (hm : 10 < ((m : ℝ) + 1) * d) {M : ℕ}
    (hM : 1 ≤ M) (hcap : ∀ s, sumRep A s ≤ M) :
    1 / (4 * 4 ^ m * (M : ℝ) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity :=
  one_div_le_lowerDensity_four_le_sumRep_of_lt_lowerDensity A hd.2 m hm hM hcap

example (A : Set ℕ) (hA : 0 < (A + A).lowerDensity)
    (hcap : ∃ M : ℕ, ∀ s, sumRep A s ≤ M) :
    0 < {s : ℕ | 4 ≤ sumRep A s}.lowerDensity := by
  obtain ⟨M, hM⟩ := hcap
  exact lowerDensity_four_le_sumRep_pos_of_pos_lowerDensity A hA hM

example (A : Set ℕ) (hA : 1 / 2 < (A + A).lowerDensity) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / 4398046511104 ≤ (fourfoldSquareMass A X : ℝ) := by
  simpa only [show 4 * (4 : ℝ) ^ 20 = 4398046511104 by norm_num] using
    eventually_le_fourfoldSquareMass_of_lt_lowerDensity A hA 20 (by norm_num)

#print axioms ErdosSwarm.Erdos28.eventually_le_fourfoldSquareMass_of_lt_lowerDensity
#print axioms ErdosSwarm.Erdos28.one_div_le_lowerDensity_four_le_sumRep_of_lt_lowerDensity
#print axioms ErdosSwarm.Erdos28.lowerDensity_four_le_sumRep_pos_of_pos_lowerDensity
