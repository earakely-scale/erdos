import ErdosSwarm

/-!
# Check: Erdős #90, small values of the unit-distance function `u(n)`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos90/small/CheckSmall.lean`
-/

open Finset
open scoped EuclideanGeometry

-- FC's definition unfolded: `u(n)` is the `sSup` of the unit-distance counts of `n`-point sets.
example (n : ℕ) : Erdos90.maxUnitDistances n =
    sSup {unitDistNum points | (points : Finset ℝ²) (_ : points.card = n)} := rfl

-- The five statements.
example {X : Type*} [MetricSpace X] (s : Finset X)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = 1) : unitDistNum s = (#s).choose 2 :=
  ErdosSwarm.Erdos90Small.unitDistNum_eq_choose_two s h
example (n : ℕ) : Erdos90.maxUnitDistances n ≤ n.choose 2 :=
  ErdosSwarm.Erdos90Small.maxUnitDistances_le_choose n
example (s : Finset ℝ²) : unitDistNum s ≤ Erdos90.maxUnitDistances #s :=
  ErdosSwarm.Erdos90Small.le_maxUnitDistances s
example : Erdos90.maxUnitDistances 2 = 1 := ErdosSwarm.Erdos90Small.maxUnitDistances_two
example : Erdos90.maxUnitDistances 3 = 3 := ErdosSwarm.Erdos90Small.maxUnitDistances_three

-- `u(0) = u(1) = 0`, from `u(n) ≤ C(n, 2)`.
example : Erdos90.maxUnitDistances 0 = 0 :=
  Nat.le_zero.1 ((ErdosSwarm.Erdos90Small.maxUnitDistances_le_choose 0).trans (by decide))
example : Erdos90.maxUnitDistances 1 = 0 :=
  Nat.le_zero.1 ((ErdosSwarm.Erdos90Small.maxUnitDistances_le_choose 1).trans (by decide))

/--
info: 'ErdosSwarm.Erdos90Small.maxUnitDistances_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos90Small.maxUnitDistances_two
/--
info: 'ErdosSwarm.Erdos90Small.maxUnitDistances_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos90Small.maxUnitDistances_three
