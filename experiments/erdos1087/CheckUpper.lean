import ErdosSwarm

/-!
# Check: Erdős #1087, `erdos_1087.variants.upper`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1087/CheckUpper.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1087.erdos_1087.variants.upper :=
  ErdosSwarm.Results.erdos_1087_variants_upper

-- The same statement, written out token for token as in FC 1087.lean.
section Literal

open Filter Asymptotics
open scoped EuclideanGeometry

namespace Erdos1087

example :
    (fun n : ℕ ↦ (f n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (7 / 2 : ℝ) :=
  ErdosSwarm.Results.erdos_1087_variants_upper

end Erdos1087

end Literal

section Steps

open scoped EuclideanGeometry

-- The explicit constant: `f(n) ≤ 4 n^{7/2}` for every `n`.
example (n : ℕ) : (Erdos1087.f n : ℝ) ≤ 4 * (n : ℝ) ^ (7 / 2 : ℝ) :=
  ErdosSwarm.Erdos1087.f_le n

-- The integer form: `f(n)² ≤ 16 n⁷`.
example (n : ℕ) : Erdos1087.f n ^ 2 ≤ 16 * n ^ 7 :=
  ErdosSwarm.Erdos1087.sq_f_le n

-- Isosceles triples: `T² ≤ 4 n⁵`. Pairs of pairs at equal distances: `Q² ≤ 4 n⁷`.
example (P : Finset ℝ²) : (ErdosSwarm.Erdos1087.isosceles P).card ^ 2 ≤ 4 * P.card ^ 5 :=
  ErdosSwarm.Erdos1087.sq_card_isosceles_le P

example (P : Finset ℝ²) : (ErdosSwarm.Erdos1087.equalPairs P).card ^ 2 ≤ 4 * P.card ^ 7 :=
  ErdosSwarm.Erdos1087.sq_card_equalPairs_le P

-- Ordered pairs at one distance `r`: `M² ≤ 4 n³`.
example (P : Finset ℝ²) (r : ℝ) :
    ((P ×ˢ P).filter fun x => x.1 ≠ x.2 ∧ dist x.1 x.2 = r).card ^ 2 ≤ 4 * P.card ^ 3 :=
  ErdosSwarm.Erdos1087.sq_card_dist_le P r

-- A sanity check: four points are never more than `C(4, 4) = 1` degenerate set.
example (P : Finset ℝ²) (h : P.card = 4) : Erdos1087.degenerateCount P ≤ 1 := by
  have := Erdos1087.degenerateCount_le P
  rw [h] at this
  simpa using this

end Steps

/--
info: 'ErdosSwarm.Results.erdos_1087_variants_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1087_variants_upper
