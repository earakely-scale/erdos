import ErdosSwarm

/-!
# Check: Erdős #652, `erdos_652.variants.first`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos652/CheckFirst.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos652.erdos_652.variants.first :=
  ErdosSwarm.Results.erdos_652_variants_first

-- The same statement, written out token for token as in FC 652.lean:75-77.
section Literal

open Filter
open scoped EuclideanGeometry

namespace Erdos652

example (n : ℕ) (hn : 2 ≤ n) :
    ∃ points : Finset ℝ², points.card = n ∧
      ∃ point ∈ points, distinctDistancesFrom points point = 1 :=
  ErdosSwarm.Results.erdos_652_variants_first n hn

end Erdos652

end Literal

section Cases

open scoped EuclideanGeometry
open ErdosSwarm.Erdos652

-- The smallest case `n = 2` and a larger one.
example : ∃ points : Finset ℝ², points.card = 2 ∧
    ∃ point ∈ points, distinctDistancesFrom points point = 1 :=
  first 2 le_rfl

example : ∃ points : Finset ℝ², points.card = 100 ∧
    ∃ point ∈ points, distinctDistancesFrom points point = 1 :=
  first 100 (by norm_num)

-- The construction: unit-circle points, pairwise distinct, none at the origin.
example (k : ℕ) : dist (circlePt k) 0 = 1 := by
  rw [dist_zero_right, norm_circlePt]

example : circlePt 0 ≠ circlePt 1 := fun h => by
  have := circlePt_injective h
  omega

example (k : ℕ) : circlePt k ≠ 0 := fun h => by
  have := norm_circlePt k
  rw [h, norm_zero] at this
  exact zero_ne_one this

-- `n = 1` is excluded upstream: a single point determines no distance to other points.
example (p : ℝ²) : distinctDistancesFrom {p} p = 0 := by
  simp [distinctDistancesFrom]

end Cases

/--
info: 'ErdosSwarm.Results.erdos_652_variants_first' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_652_variants_first

/-- info: 'ErdosSwarm.Erdos652.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.first
