import ErdosSwarm

/-! # Weighted representation excess and the first mean under a cap -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite)

example (c : ℝ) (hc : c < 1 / 12) : ∀ᶠ X : ℕ in atTop,
    c ≤ ((∑ s ∈ range X, sumRep A s * (sumRep A s - 2) : ℕ) : ℝ) / X :=
  eventually_le_representationExcessMass_div A hA hc

example (M : ℕ) (hM : 1 ≤ M) (hcap : ∀ s, sumRep A s ≤ M)
    (b : ℝ) (hb : b < 2 + 1 / (12 * (M : ℝ))) : ∀ᶠ X : ℕ in atTop,
    b ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X :=
  eventually_le_sumRep_mean_of_cap A hA hM hcap hb

-- For a cap of four the limiting lower bound is 97/48, strictly above 101/50.
example (hcap : ∀ s, sumRep A s ≤ 4) : ∀ᶠ X : ℕ in atTop,
    (101 / 50 : ℝ) ≤ ((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X :=
  eventually_le_sumRep_mean_of_cap A hA (by decide : 0 < 4) hcap (by norm_num)

#print axioms eventually_le_representationExcessMass_div
#print axioms eventually_le_sumRep_mean_of_cap
