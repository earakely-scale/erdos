import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #898 (the Erdős–Mordell inequality). Run from the repository root with
`lake env lean -DwarningAsError=true` on this file; the expected output is empty.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos898.erdos_898 := ErdosSwarm.Results.erdos_898

namespace Erdos898

open Affine EuclideanGeometry

-- the FC statement, token for token (FC 898.lean, `theorem erdos_898`)
example (A B C P L M N : ℝ²) (hABC : AffineIndependent ℝ ![A, B, C])
    (hP : P ∈ interior (convexHull ℝ ({A, B, C} : Set ℝ²)))
    (hN : N ∈ line[ℝ, A, B]) (hPN : line[ℝ, P, N].direction ⟂ line[ℝ, A, B].direction)
    (hM : M ∈ line[ℝ, B, C]) (hPM : line[ℝ, P, M].direction ⟂ line[ℝ, B, C].direction)
    (hL : L ∈ line[ℝ, C, A]) (hPL : line[ℝ, P, L].direction ⟂ line[ℝ, C, A].direction) :
    dist P A + dist P B + dist P C ≥ 2 * (dist P M + dist P N + dist P L) :=
  ErdosSwarm.Results.erdos_898 A B C P L M N hABC hP hN hPN hM hPM hL hPL

end Erdos898

open ErdosSwarm.Erdos898 Erdos898 EuclideanGeometry Affine

-- the steps of the proof
-- feet: `|AB| · PN` is the absolute cross product of `B - A` and `P - A`
example {A B P N : ℝ²} (hN : N ∈ line[ℝ, A, B])
    (hPN : line[ℝ, P, N].direction ⟂ line[ℝ, A, B].direction) :
    dist A B * dist P N = |(B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)| :=
  foot_dist hN hPN
-- a point of the closed triangle has nonnegative barycentric coordinates
example {A B C P : ℝ²} (hP : P ∈ convexHull ℝ ({A, B, C} : Set ℝ²)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      ∀ i, P i = α * A i + β * B i + γ * C i :=
  convexHull_triple hP
-- the vertex inequality at `A` (Cauchy–Schwarz on `W = (c/b)(C - A) - (b/c)(B - A)`)
example {A B C P : ℝ²} (hAB : A ≠ B) (hAC : A ≠ C) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hP : ∀ i, P i - A i = β * (B i - A i) + γ * (C i - A i)) :
    dist A B / dist A C * (β * |D A B C|) + dist A C / dist A B * (γ * |D A B C|)
      ≤ dist B C * dist P A :=
  vertex hAB hAC hβ hγ hP

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_898' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_898
