import ErdosSwarm

/-! # Affine comparisons for cubic and first representation means -/

open AdditiveCombinatorics ErdosSwarm.Erdos28 Filter Finset
open scoped Classical Pointwise

example (A : Set ℕ) (X : ℕ) {m : ℕ} (hm : 2 ≤ m) (heven : Even m) :
    let H := m * (m + 2) - 4
    (8 + 2 * H) * X + (2 * m + 4) * representationExcessMass A X ≤
      (∑ s ∈ range X, sumRep A s ^ 3) + H * (∑ s ∈ range X, sumRep A s) +
        (8 + 2 * H) * ((range X).filter (fun s => sumRep A s = 0)).card +
        (7 + H) * ((range X).filter (fun s => Odd (sumRep A s))).card :=
  cubic_first_moment_comparison A X hm heven

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    {b : ℝ} (hb : b < 8 + (2 * (m : ℝ) + 4) / 3) :
    ∀ᶠ X : ℕ in atTop, b ≤ ((∑ s ∈ range X, sumRep A s ^ 3 : ℕ) : ℝ) / X +
      ((m : ℝ) * (m + 2) - 4) * (((∑ s ∈ range X, sumRep A s : ℕ) : ℝ) / X - 2) :=
  eventually_le_cubic_add_first_mean A hA hm heven hb

example (A : Set ℕ) :
    (∑ s ∈ range 0, sumRep A s ^ 3) = 0 ∧ (∑ s ∈ range 0, sumRep A s) = 0 ∧
    representationExcessMass A 0 = 0 ∧ ((range 0).filter (fun s => sumRep A s = 0)).card = 0 ∧
    ((range 0).filter (fun s => Odd (sumRep A s))).card = 0 := by
  simp [representationExcessMass]

-- At the three roots the uncorrected scalar inequality is an equality.
example (m r : ℤ) (h : r = 2 ∨ r = m ∨ r = m + 2) :
    r ^ 3 + (m * (m + 2) - 4) * (r - 2) - 8 - (2 * m + 4) * (r * (r - 2)) = 0 := by
  rw [cubic_first_slack]
  rcases h with rfl | rfl | rfl <;> simp

-- The odd midpoint loses exactly m - 1 before the odd-target correction.
example (m : ℤ) :
    (m + 1) ^ 3 + (m * (m + 2) - 4) * (m + 1 - 2) - 8 -
      (2 * m + 4) * ((m + 1) * (m + 1 - 2)) = -(m - 1) := by
  rw [cubic_first_slack]
  ring

private def intervalFive : Finset ℕ := range 5

-- For m = 4 the first ten counts include the exceptional midpoint five and a missing sum.
example : sumRep (intervalFive : Set ℕ) 4 = 5 ∧
    (∑ s ∈ range 10, sumRep (intervalFive : Set ℕ) s ^ 3) = 325 ∧
    (∑ s ∈ range 10, sumRep (intervalFive : Set ℕ) s) = 25 ∧
    representationExcessMass (intervalFive : Set ℕ) 10 = 37 ∧
    ((range 10).filter (fun s => sumRep (intervalFive : Set ℕ) s = 0)).card = 1 ∧
    ((range 10).filter (fun s => Odd (sumRep (intervalFive : Set ℕ) s))).card = 5 := by
  unfold representationExcessMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

#print axioms cubic_first_slack
#print axioms cubic_first_moment_comparison
#print axioms eventually_le_cubic_add_first_mean
