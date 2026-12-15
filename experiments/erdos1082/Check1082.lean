import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #1082, `parts.ii`: eight points of the plane, no three on a line, each with
only three distinct distances to the others (Harborth). Run from the repository root with
`lake env lean -DwarningAsError=true` on this file; the expected output is empty.
-/

open ErdosSwarm.Erdos1082 EuclideanGeometry

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1082.erdos_1082.parts.ii :=
  ErdosSwarm.Results.erdos_1082_parts_ii

namespace Erdos1082

open EuclideanGeometry

-- the FC statement, token for token (FC 1082.lean, `theorem erdos_1082.parts.ii`)
set_option linter.unusedVariables false in
example :
    ¬ ∀ (A : Finset ℝ²) (hA : A.Nonempty) (hA_n3c : NonTrilinear (A : Set ℝ²)),
    ∃ (a : ℝ²) (ha : a ∈ A), A.card / 2 ≤ distinctDistancesFrom A a :=
  ErdosSwarm.Results.erdos_1082_parts_ii

-- the FC predicate, unfolded
example (A : Set ℝ²) :
    NonTrilinear A ↔ A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z}) := Iff.rfl

end Erdos1082

-- the witness: the square `(±2, 0), (0, ±2)` and the turned square `(±(1 + √3), ±(1 + √3))`
example : P 0 = !₂[((2 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * √3, ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * √3] := rfl
example : P 6 = !₂[((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * √3, ((-1 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ) * √3] :=
  rfl

-- eight distinct points, no three on a line
example : A.card = 8 := A_card
example : NonTrilinear (A : Set ℝ²) := A_nonTrilinear

-- two distances: side of the square, and square to turned square
example : dist (P 0) (P 1) = √8 := by rw [dist_P]; norm_num [UZ, VZ, XA, XB, YA, YB]
example : dist (P 4) (P 0) = √((UZ 4 0 : ℝ) + VZ 4 0 * √3) ∧ UZ 4 0 = 8 ∧ VZ 4 0 = 0 :=
  ⟨dist_P 4 0, by decide, by decide⟩

-- the integer certificates
example : ∀ i : Fin 8,
    ((Finset.univ.erase i).image fun j => (UZ j i, VZ j i)).card ≤ 3 := three_values
example : ∀ i j k : Fin 8, i ≠ j → j ≠ k → i ≠ k → CU i j k ^ 2 ≠ 3 * CV i j k ^ 2 := cross_ne

-- at most three distances from every point, while `⌊8/2⌋ = 4`
example : ∀ a ∈ A, distinctDistancesFrom A a ≤ 3 := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  exact distinctDistancesFrom_le i
example : A.card / 2 = 4 := by rw [A_card]

-- the geometric lemma behind the collinearity check
example {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0 := collinear_cross h

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_1082_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1082_parts_ii
