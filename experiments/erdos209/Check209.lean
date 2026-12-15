import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #209: four pairwise non-parallel lines, no point on four of them, and no Gallai
triangle. Run from the repository root with `lake env lean -DwarningAsError=true` on this file;
the expected output is empty.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos209.erdos_209 := ErdosSwarm.Results.erdos_209

namespace Erdos209

open EuclideanGeometry Affine

-- the FC statement, token for token (FC 209.lean, `theorem erdos_209`)
example :
    ¬ ∀ d : ℕ, 4 ≤ d → ∀ A : Finset (AffineSubspace ℝ ℝ²), A.card = d →
      (∀ L ∈ A, IsLine L) →
      ((A : Set (AffineSubspace ℝ ℝ²)).Pairwise fun L₁ L₂ => ¬ L₁ ∥ L₂) →
      (∀ p : ℝ², pointMultiplicity A p ≤ 3) →
      HasGallaiTriangle A :=
  ErdosSwarm.Results.erdos_209

-- the FC definitions, unfolded
example (A : Finset (AffineSubspace ℝ ℝ²)) (p : ℝ²) :
    pointMultiplicity A p = {L ∈ (A : Set (AffineSubspace ℝ ℝ²)) | p ∈ L}.ncard := rfl
example (A : Finset (AffineSubspace ℝ ℝ²)) :
    HasGallaiTriangle A ↔
      ∃ L₁ ∈ A, ∃ L₂ ∈ A, ∃ L₃ ∈ A, L₁ ≠ L₂ ∧ L₂ ≠ L₃ ∧ L₁ ≠ L₃ ∧
        ∃ p₁ p₂ p₃ : ℝ², p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
          p₁ ∈ L₁ ∧ p₁ ∈ L₂ ∧ p₂ ∈ L₂ ∧ p₂ ∈ L₃ ∧ p₃ ∈ L₃ ∧ p₃ ∈ L₁ ∧
          pointMultiplicity A p₁ = 2 ∧ pointMultiplicity A p₂ = 2 ∧
          pointMultiplicity A p₃ = 2 := Iff.rfl

end Erdos209

open ErdosSwarm.Erdos209 Erdos209 EuclideanGeometry Affine

-- the family: three lines through the origin and one line missing it
example : la = line[ℝ, !₂[0, 0], !₂[1, 0]] := rfl
example : lb = line[ℝ, !₂[0, 0], !₂[0, 1]] := rfl
example : lc = line[ℝ, !₂[0, 0], !₂[1, 1]] := rfl
example : ld = line[ℝ, !₂[1, 2], !₂[2, 0]] := rfl
open scoped Classical in
example : L4 = {la, lb, lc, ld} := rfl
example : L4.card = 4 := L4_card

-- the hypotheses: lines, pairwise non-parallel, at most three through a point
example : IsLine la ∧ IsLine lb ∧ IsLine lc ∧ IsLine ld :=
  ⟨isLine_pair O_ne_a, isLine_pair O_ne_b, isLine_pair O_ne_c, isLine_pair d_ne⟩
example : ¬ la ∥ lb ∧ ¬ la ∥ lc ∧ ¬ la ∥ ld ∧ ¬ lb ∥ lc ∧ ¬ lb ∥ ld ∧ ¬ lc ∥ ld :=
  ⟨ab, ac, ad, bc, bd, cd⟩
example : ∀ p : ℝ², pointMultiplicity L4 p ≤ 3 := mult_le

-- the origin is on exactly three lines, and the lines through it meet only there
example : pointMultiplicity L4 O = 3 := mult_O
example : O ∉ ld := O_not_mem_d
example {x : ℝ²} (ha : x ∈ la) (hb : x ∈ lb) : x = O := eq_O_ab ha hb

-- the conclusion
example : ¬ HasGallaiTriangle L4 := no_gallai

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_209' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_209
