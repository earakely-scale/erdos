import ErdosSwarm

/-! Lower means for all sufficiently large cutoffs of a cofinite basis. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite)

example {k : ℕ} (hk : 3 ≤ k) {c : ℝ} (hc : c < (2 : ℝ) ^ k + (4 ^ k - 2 ^ k) / 24) :
    ∀ᶠ X : ℕ in atTop, c ≤ ((∑ s ∈ range X, sumRep A s ^ k : ℕ) : ℝ) / X :=
  eventually_le_sumRep_power_mean A hA hk hc

example {c : ℝ} (hc : c < 13 / 3) :
    ∀ᶠ X : ℕ in atTop, c ≤ ((∑ s ∈ range X, sumRep A s ^ 2 : ℕ) : ℝ) / X :=
  eventually_le_sumRep_square_mean A hA hc

-- The three strict levels hold together at every sufficiently large cutoff.
example {u v w : ℝ} (hu : u < 13 / 3) (hv : v < 31 / 3) (hw : w < 26) :
    ∀ᶠ X : ℕ in atTop,
      u ≤ ((∑ s ∈ range X, sumRep A s ^ 2 : ℕ) : ℝ) / X ∧
      v ≤ ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X ∧
      w ≤ ((∑ s ∈ range X, sumRep A s ^ 4 : ℕ) : ℝ) / X := by
  have h3 := eventually_le_sumRep_power_mean A hA (by decide : 3 ≤ 3)
    (c := v) (by norm_num; exact hv)
  have h4 := eventually_le_sumRep_power_mean A hA (by decide : 3 ≤ 4)
    (c := w) (by norm_num; exact hw)
  exact (eventually_le_sumRep_square_mean A hA hu).and (h3.and h4)

#print axioms eventually_le_sumRep_power_mean
#print axioms eventually_le_sumRep_square_mean
