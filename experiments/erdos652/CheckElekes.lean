import ErdosSwarm

/-!
# Check: Erdős #652, `erdos_652.variants.elekes`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos652/CheckElekes.lean`
-/

-- The FC statement, taken verbatim by `type_of%`, from the Results export and the module.
example : type_of% @_root_.Erdos652.erdos_652.variants.elekes :=
  ErdosSwarm.Results.erdos_652_variants_elekes

example : type_of% @_root_.Erdos652.erdos_652.variants.elekes :=
  ErdosSwarm.Erdos652.elekes

-- The same statement, written out token for token as in FC 652.lean:93-94, and with
-- `AdmissibleConstant` unfolded as in FC 652.lean:42-46.
section Literal

open Filter
open scoped EuclideanGeometry

namespace Erdos652

example : ∀ k : ℕ, ∃ a : ℝ, AdmissibleConstant k a :=
  ErdosSwarm.Results.erdos_652_variants_elekes

open scoped Classical in
example (k : ℕ) : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∃ points : Finset ℝ²,
    points.card = n ∧
      k ≤ (points.filter fun point => (distinctDistancesFrom points point : ℝ) <
        a * Real.sqrt n).card :=
  ErdosSwarm.Results.erdos_652_variants_elekes k

end Erdos652

end Literal

section Cases

open Filter
open scoped EuclideanGeometry
open ErdosSwarm.Erdos652

-- The explicit constant `2k + 2`, at `k = 0, 1, 5`, and the bound `α_k ≤ 2k + 2`.
example : Erdos652.AdmissibleConstant 0 2 := by
  simpa using admissibleConstant 0

example : Erdos652.AdmissibleConstant 1 4 := by
  have h := admissibleConstant 1
  norm_num at h
  exact h

example : Erdos652.AdmissibleConstant 5 12 := by
  have h := admissibleConstant 5
  norm_num at h
  exact h

example (k : ℕ) : Erdos652.alpha k ≤ 2 * k + 2 := alpha_le k

-- A concrete squared distance: from `c₂ = (2, 0)` to `g(1, 2) = (1, √(3² + 2 − 1²))` with
-- `s = 3`, the squared distance is `s² + z − 2ix + i² = 9 + 2 − 4 + 4 = 11`.
example : dist (gridPt 3 1 2) (centre 2) = Real.sqrt 11 := by
  rw [dist_gridPt_centre (by norm_num)]
  norm_num

-- Centre–centre distances are integers: `|c₄ − c₁| = 3`.
example : dist (centre 1) (centre 4) = 3 := by
  rw [dist_centre_centre]
  norm_num

-- Grid points are distinct from centres and pairwise distinct.
example : gridPt 3 0 0 ≠ centre 0 := gridPt_ne_centre (by norm_num) 0 0

example : gridPt 3 1 0 ≠ gridPt 3 1 2 := fun h => by
  have := gridPt_injOn 3 (x₁ := (1, 0)) (x₂ := (1, 2)) (by simp) (by simp) h
  simp at this

end Cases

/--
info: 'ErdosSwarm.Results.erdos_652_variants_elekes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_652_variants_elekes

/--
info: 'ErdosSwarm.Erdos652.admissibleConstant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.admissibleConstant

/-- info: 'ErdosSwarm.Erdos652.alpha_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.alpha_le
