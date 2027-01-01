import ErdosSwarm

/-! General tilts, both endpoints, and singleton windows. -/

open ErdosSwarm.Erdos30 Finset
open scoped Pointwise

example {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (hne : A.Nonempty)
    (T : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let J : ℝ := (A + range (T+1)).card
    let k : ℝ := A.card
    J ≤ k^2 → k^2 + u*T/3 ≤ J + k*(J+T)*((1+u^2/3)/(T+1)) :=
  sidon_thickening hs hne T hu hu'

example {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (hne : A.Nonempty)
    (T : ℕ) :
    let J : ℝ := (A + range (T+1)).card
    let k : ℝ := A.card
    J ≤ k^2 → k^2 ≤ J + k*(J+T)*(1/(T+1)) := by
  simpa using sidon_thickening hs hne T (le_refl 0) zero_le_one

example {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (hne : A.Nonempty)
    (T : ℕ) :
    let J : ℝ := (A + range (T+1)).card
    let k : ℝ := A.card
    J ≤ k^2 → k^2 + T/3 ≤ J + k*(J+T)*((1+1/3)/(T+1)) := by
  simpa using sidon_thickening hs hne T zero_le_one (le_refl 1)

example {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (hne : A.Nonempty)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let J : ℝ := (A + range 1).card
    let k : ℝ := A.card
    J ≤ k^2 → k^2 ≤ J + k*J*(1+u^2/3) := by
  simpa using sidon_thickening hs hne 0 hu hu'

#print axioms sidon_thickening
