import ErdosSwarm

/-!
# Check: Erdős #657, Straus's isosceles-free sets

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos657/CheckStraus.lean`

Restates `erdos_657.variants.straus` token for token as in the pinned FC `657.lean` and via
`type_of%`, evaluates the construction at `k = 0, 1, 2`, and pins the axioms of the new constants
and of the `Results` entry.
-/

open scoped EuclideanGeometry

namespace Erdos657

-- The FC statement, token for token (FC `657.lean`, `erdos_657.variants.straus`).
example (k : ℕ) :
    ∃ A : Finset (ℝ^k), A.card = 2 ^ k ∧ (A : Set (ℝ^k)).IsIsoscelesFree ∧
      distinctDistances A ≤ 2 ^ k - 1 :=
  ErdosSwarm.Erdos657.straus k

-- The same statement, proved by the `Results` export.
example (k : ℕ) :
    ∃ A : Finset (ℝ^k), A.card = 2 ^ k ∧ (A : Set (ℝ^k)).IsIsoscelesFree ∧
      distinctDistances A ≤ 2 ^ k - 1 :=
  ErdosSwarm.Results.erdos_657_variants_straus k

end Erdos657

example : type_of% @_root_.Erdos657.erdos_657.variants.straus := ErdosSwarm.Erdos657.straus

example : type_of% @_root_.Erdos657.erdos_657.variants.straus :=
  ErdosSwarm.Results.erdos_657_variants_straus

section Cases

open ErdosSwarm.Erdos657

-- Binary weights: `{0, 2} ↦ 1 + 4`.
example : weight ({0, 2} : Finset (Fin 3)) = 5 := by decide

-- `k = 0`: one point and no distances, so the bound `2 ^ 0 - 1 = 0` is attained.
example : (strausSet 0).card = 1 := card_strausSet 0

example : distinctDistances (strausSet 0) = 0 :=
  Nat.le_zero.mp (distinctDistances_strausSet_le 0)

-- `k = 1`: the two points `0` and `1` at distance `1`.
example : dist (pt (∅ : Finset (Fin 1))) (pt {0}) = 1 := by
  rw [dist_pt, show symmDiff (∅ : Finset (Fin 1)) {0} = {0} by decide,
    show weight ({0} : Finset (Fin 1)) = 1 by decide]
  simp

-- `k = 2`: the unit side from `pt ∅` to `pt {0} = (1, 0)`.
example : dist (pt (∅ : Finset (Fin 2))) (pt {0}) = 1 := by
  rw [dist_pt, show symmDiff (∅ : Finset (Fin 2)) {0} = {0} by decide,
    show weight ({0} : Finset (Fin 2)) = 1 by decide]
  simp

-- `k = 2`: `pt {0} = (1, 0)` and `pt {1} = (0, √2)` are at distance `√3`, while `pt ∅` is at
-- distances `1` and `√2` from them, so this triangle has three different side lengths.
example : dist (pt ({0} : Finset (Fin 2))) (pt {1}) = Real.sqrt 3 := by
  rw [dist_pt, show symmDiff ({0} : Finset (Fin 2)) {1} = {0, 1} by decide,
    show weight ({0, 1} : Finset (Fin 2)) = 3 by decide]
  norm_num

example : dist (pt (∅ : Finset (Fin 2))) (pt {1}) = Real.sqrt 2 := by
  rw [dist_pt, show symmDiff (∅ : Finset (Fin 2)) {1} = {1} by decide,
    show weight ({1} : Finset (Fin 2)) = 2 by decide]
  norm_num

example : (strausSet 2).card = 4 := card_strausSet 2

example : distinctDistances (strausSet 2) ≤ 3 := distinctDistances_strausSet_le 2

end Cases

/--
info: 'ErdosSwarm.Erdos657.weight_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.weight_injective

/--
info: 'ErdosSwarm.Erdos657.dist_pt_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.dist_pt_sq

/--
info: 'ErdosSwarm.Erdos657.dist_pt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.dist_pt

/--
info: 'ErdosSwarm.Erdos657.symmDiff_eq_of_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.symmDiff_eq_of_dist_eq

/--
info: 'ErdosSwarm.Erdos657.pt_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.pt_injective

/--
info: 'ErdosSwarm.Erdos657.mem_strausSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.mem_strausSet

/--
info: 'ErdosSwarm.Erdos657.card_strausSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.card_strausSet

/--
info: 'ErdosSwarm.Erdos657.isIsoscelesFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.isIsoscelesFree

/--
info: 'ErdosSwarm.Erdos657.distinctDistances_strausSet_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.distinctDistances_strausSet_le

/--
info: 'ErdosSwarm.Erdos657.straus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos657.straus

/--
info: 'ErdosSwarm.Results.erdos_657_variants_straus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_657_variants_straus
