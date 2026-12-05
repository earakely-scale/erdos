import Mathlib.Data.Fin.Basic

/-!
# Integer profiles of the coupled-shift allocation table

An ordinate is the numerator of a height with denominator `16384`.
The two entry formats are those of `upper-smaller-k3/allocations-32.json`.
-/

namespace ErdosSwarm.Erdos530Gap75

inductive Alloc32Shape where
  /-- One profile on the listed grid nodes. -/
  | knots (nodes : List ℕ)
  /-- Two profiles up to the common radius, both sampled every eight nodes. -/
  | radius (r : ℕ)

/-- An inclusive interval of overlaps and its twelve signed bands, in file order. -/
structure Alloc32Row where
  lo : ℕ
  hi : ℕ
  shape : Alloc32Shape
  heights : Array (Array (Fin 16385))

namespace Alloc32Row

/-- Floor the weighted average of two integer ordinates. The nonnegative weights are
the distances to the opposite knots, so this also rounds a decreasing segment down. -/
private def blend (a b : ℕ) (p q : Fin 16385) : Fin 16385 :=
  ⟨(a * p.val + b * q.val) / (a + b), Nat.lt_succ_of_le (Nat.div_le_of_le_mul (calc
    a * p.val + b * q.val ≤ a * 16384 + b * 16384 :=
      Nat.add_le_add (Nat.mul_le_mul_left a (Nat.le_of_lt_succ p.isLt))
        (Nat.mul_le_mul_left b (Nat.le_of_lt_succ q.isLt))
    _ = (a + b) * 16384 := (Nat.add_mul ..).symm))⟩

/-- Interpolate successive knots, extending the last ordinate past the final knot. -/
private def knotProfile (nodes : List ℕ) (ys : Array (Fin 16385)) (x : ℕ) : Fin 16385 :=
  let rec go (left j : ℕ) : List ℕ → Fin 16385
    | [] => ys.getD j 0
    | right :: rest =>
      if x < right then
        blend (right - x) (x - left) (ys.getD j 0) (ys.getD (j + 1) 0)
      else go right (j + 1) rest
  match nodes with
  | [] => 0
  | first :: rest => go first 0 rest

/-- A radius row stores the left ordinates before the radius, the right ordinates before
the radius, then their common endpoint. Read either profile with constant extension. -/
private def radiusProfile (r : ℕ) (ys : Array (Fin 16385)) (right : Bool) (x : ℕ) : Fin 16385 :=
  let n := r / 8
  let j := x / 8
  if j < n then
    let start := if right then n else 0
    let next := if j + 1 = n then 2 * n else start + j + 1
    let t := x % 8
    blend (8 - t) t (ys.getD (start + j) 0) (ys.getD next 0)
  else ys.getD (2 * n) 0

/-- One signed band's profile at distance `x` from the designated endpoint. A knot
entry has a single profile. -/
def profile (row : Alloc32Row) (band : ℕ) (right : Bool) (x : ℕ) : Fin 16385 :=
  let ys := row.heights.getD band #[]
  match row.shape with
  | .knots nodes => knotProfile nodes ys x
  | .radius r => radiusProfile r ys right x

/-- Numerator at distances `x, y` from the two overlap endpoints. In a radius entry
the right profile takes its common endpoint value for `y ≥ r`. -/
def height (row : Alloc32Row) (band x y : ℕ) : Fin 16385 :=
  match row.shape with
  | .knots _ => row.profile band false x
  | .radius r => if x < r then row.profile band false x else row.profile band true y

end Alloc32Row
end ErdosSwarm.Erdos530Gap75
