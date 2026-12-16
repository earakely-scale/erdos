import ErdosSwarm

/-!
# Check: Erdős #100, `erdos_100_piepmeyer`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos100/piepmeyer/CheckPiepmeyer.lean`

The FC statement `erdos_100_piepmeyer` is restated token for token and proved from the Results
export. A consequence is then derived: nine points of the plane with all pairwise distances at
least `1` and diameter `< 5` (taking `p₂ = q₂` in `DistancesSeparated`). The axioms of the
export are pinned.
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos100.erdos_100_piepmeyer :=
  ErdosSwarm.Results.erdos_100_piepmeyer

-- The same statement, written out token for token as in FC 100.lean.
section Literal

open Set Metric Filter Real
open scoped EuclideanGeometry

namespace Erdos100

theorem erdos_100_piepmeyer' :
    ∃ A : Finset ℝ², A.card = 9 ∧ DistancesSeparated A ∧
      diam (A : Set ℝ²) < 5 :=
  ErdosSwarm.Results.erdos_100_piepmeyer

end Erdos100

end Literal

section Instance

open scoped EuclideanGeometry

/-- Nine points of the plane, pairwise at distance at least `1`, with diameter `< 5`. -/
example : ∃ A : Finset ℝ², A.card = 9 ∧ (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧
    Metric.diam (A : Set ℝ²) < 5 := by
  obtain ⟨A, hc, hs, hd⟩ := ErdosSwarm.Results.erdos_100_piepmeyer
  refine ⟨A, hc, fun p hp q hq hpq => ?_, hd⟩
  have h := hs p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.2 hpq)
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

end Instance

/-- info: 'ErdosSwarm.Results.erdos_100_piepmeyer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_100_piepmeyer
