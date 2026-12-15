import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #213, `variants.KK08`: seven points of the plane, no three on a line, no four
on a circle, all pairwise distances integers. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file; the expected output is empty.
-/

open ErdosSwarm.Erdos213

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos213.erdos_213.variants.KK08 :=
  ErdosSwarm.Results.erdos_213_variants_KK08

open EuclideanGeometry

namespace Erdos213

-- the FC statement, token for token (FC 213.lean: `theorem erdos_213.variants.KK08 : Erdos213For 7`)
example : Erdos213For 7 := ErdosSwarm.Results.erdos_213_variants_KK08

-- the FC predicate, unfolded token for token (FC 213.lean, `def Erdos213For`)
example : Erdos213For 7 ↔ ∃ S : Set ℝ², S.Finite ∧ S.ncard = 7 ∧
    NonTrilinear S ∧
    (∀ Q : Set ℝ², Q ⊆ S ∧ Q.ncard = 4 → ¬ EuclideanGeometry.Cospherical Q) ∧
    (S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast) := Iff.rfl

end Erdos213

open scoped EuclideanGeometry

-- the witness: `P i = (X i / 44540, Y i · √2002 / 44540)`
example : P 2 = !₂[((381580880 : ℤ) : ℝ) / 44540, ((1083360 : ℤ) : ℝ) * √2002 / 44540] := rfl
example : X 6 = 522540360 ∧ Y 6 = -18641280 := ⟨rfl, rfl⟩

-- the diameter and a short side
example : dist (P 0) (P 1) = 22270 := by rw [dist_P]; rfl
example : dist (P 3) (P 4) = 5780 := by rw [dist_P]; rfl

-- the three integer certificates
example : ∀ i j : Fin 7, (X i - X j) ^ 2 + 2002 * (Y i - Y j) ^ 2 = (44540 * dtab i j) ^ 2 :=
  dist_sq_table
example : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → crossZ i j k ≠ 0 := crossZ_ne
example : ∀ i j k l : Fin 7, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    detZ i j k l ≠ 0 := detZ_ne

-- the two geometric lemmas behind them
example {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0 := collinear_cross h

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_213_variants_KK08' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_213_variants_KK08
