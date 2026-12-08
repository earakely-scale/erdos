import ErdosSwarm

/-! The shifted mesh limit, its zero-shift endpoint and the five-sixteenths excess bound. -/

open ErdosSwarm.Erdos28 Filter Finset Real
open scoped Pointwise Topology

-- Unfold both ends of the limit, including the value of the first mesh point.
example (c : ℝ) (hc : 0 ≤ c) :
    let F := fun (q j : ℕ) => if j = 0 then (0 : ℝ) else √(2 * (j : ℝ) / q + c)
    Tendsto (fun q : ℕ => ∑ j ∈ range q, (F q (j + 1) - F q j) * F q (q - j))
      atTop (𝓝 (√(c * (c + 2)) + (1 + c) * arcsin (1 / (1 + c)))) :=
  tendsto_excessMeshCoeff hc

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (c : ℝ) (hc : 0 ≤ c)
    (h : √(c * (c + 2)) + (1 + c) * arcsin (1 / (1 + c)) < 2) :
    ∀ᶠ X : ℕ in atTop, c ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_le_excessMass_div_of_meshLimit A hA hc h

example : excessMeshLimit 0 = π / 2 := excessMeshLimit_zero

example : Tendsto (fun q : ℕ => excessMeshCoeff q 0) atTop (𝓝 (π / 2)) := by
  simpa using tendsto_excessMeshCoeff (c := 0) le_rfl

example : (3 / 10 : ℝ) < 5 / 16 ∧ excessMeshLimit (5 / 16) < 2 :=
  ⟨by norm_num, excessMeshLimit_five_sixteenths_lt_two⟩

example (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∀ᶠ X : ℕ in atTop, 5 / 16 ≤ (representationExcessMass A X : ℝ) / X :=
  eventually_five_sixteenths_le_excessMass_div A hA

#print axioms excessMeshLimit_zero
#print axioms tendsto_excessMeshCoeff
#print axioms eventually_le_excessMass_div_of_meshLimit
#print axioms excessMeshLimit_five_sixteenths_lt_two
#print axioms eventually_five_sixteenths_le_excessMass_div
