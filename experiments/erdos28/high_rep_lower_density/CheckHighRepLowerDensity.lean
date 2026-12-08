import ErdosSwarm

/-! # Rounding and strict cutoffs for four ordered representations -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Pointwise

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (M : ℕ) (hM : ∀ s, sumRep A s ≤ M)

example : ∀ᶠ X : ℕ in atTop,
    X ≤ 96 * (M + 1) ^ 2 * ((range X).filter (fun s => 4 ≤ sumRep A s)).card + 5 :=
  eventually_four_le_sumRep_count A hA M hM

example : 0 < 1 / (96 * ((M : ℝ) + 1) ^ 2) ∧
    1 / (96 * ((M : ℝ) + 1) ^ 2) ≤ {s : ℕ | 4 ≤ sumRep A s}.lowerDensity :=
  ⟨by positivity, one_div_le_lowerDensity_four_le_sumRep A hA M hM⟩

-- At a multiple of six, no rounding error is needed.
example : ∀ᶠ m : ℕ in atTop,
    6 * m ≤ 96 * (M + 1) ^ 2 * ((range (6 * m)).filter (fun s => 4 ≤ sumRep A s)).card := by
  have ht : Tendsto (fun m : ℕ => 6 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 6 * m by omega) tendsto_id
  simpa using ht.eventually (eventually_four_le_sumRep_count_mod_six A hA M hM)

-- The last cutoff with the same block length has remainder five.
example : ∀ᶠ m : ℕ in atTop, 6 * m + 5 ≤
    96 * (M + 1) ^ 2 * ((range (6 * m + 5)).filter (fun s => 4 ≤ sumRep A s)).card + 5 := by
  have ht : Tendsto (fun m : ℕ => 6 * m + 5) atTop atTop :=
    tendsto_atTop_mono (fun m => show m ≤ 6 * m + 5 by omega) tendsto_id
  simpa [Nat.add_mod] using ht.eventually (eventually_four_le_sumRep_count_mod_six A hA M hM)

-- Both boundary sums have at least four representations and enter at the next cutoff.
example :
    ((range 6).filter (fun s => 4 ≤ sumRep (range 9 : Set ℕ) s)).card = 3 ∧
    ((range 7).filter (fun s => 4 ≤ sumRep (range 9 : Set ℕ) s)).card = 4 ∧
    ((range 11).filter (fun s => 4 ≤ sumRep (range 9 : Set ℕ) s)).card = 8 ∧
    ((range 12).filter (fun s => 4 ≤ sumRep (range 9 : Set ℕ) s)).card = 9 := by
  simp only [sumRep_eq_twice_strictSumCount]
  decide

#print axioms eventually_four_le_sumRep_count_mod_six
#print axioms eventually_four_le_sumRep_count
#print axioms one_div_le_lowerDensity_four_le_sumRep
