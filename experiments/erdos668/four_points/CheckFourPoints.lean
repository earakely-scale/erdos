import ErdosSwarm

/-!
Fixture for Erdős #668, `variants.four_points` (and `parts.ii` through FC's
`four_points_implies_parts_ii`): two unit equilateral triangles on a common edge are, up to
isometry, the only four points of the plane with `maxUnitDistances 4 = 5` unit distances.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos668

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos668.erdos_668.variants.four_points :=
  ErdosSwarm.Results.erdos_668_variants_four_points

example : type_of% @_root_.Erdos668.erdos_668.variants.four_points :=
  ErdosSwarm.Erdos668.four_points

example : type_of% @_root_.Erdos668.erdos_668.parts.ii :=
  ErdosSwarm.Results.erdos_668_parts_ii

namespace Erdos668

open Filter
open scoped EuclideanGeometry
open Erdos90

-- the FC statement, token for token (FC 668.lean:84-89, inside `namespace Erdos668`)
example :
    ∃ a b c d : ℝ², dist a b = 1 ∧ dist a c = 1 ∧ dist b c = 1 ∧ dist b d = 1 ∧ dist c d = 1 ∧
      ({a, b, c, d} : Finset ℝ²).card = 4 ∧
      ∀ B : Finset ℝ², B.card = 4 →
        (unitDistNum B = maxUnitDistances 4 ↔ ∃ f : ℝ² ≃ᵢ ℝ², f '' {a, b, c, d} = B) :=
  ErdosSwarm.Results.erdos_668_variants_four_points

-- `parts.ii`, token for token (FC 668.lean:72-75)
example :
    ¬ ∀ n : ℕ, 3 < n → ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧
      unitDistNum A = maxUnitDistances n ∧ unitDistNum B = maxUnitDistances n ∧
      ¬ ∃ f : ℝ² ≃ᵢ ℝ², f '' A = B :=
  ErdosSwarm.Results.erdos_668_parts_ii

end Erdos668

open scoped EuclideanGeometry

-- the rhombus: `a = (1/2, √3/2)`, `b = (0, 0)`, `c = (1, 0)`, `d = (1/2, -√3/2)`
example : a = !₂[1 / 2, √3 / 2] := rfl
example : b = !₂[0, 0] := rfl
example : c = !₂[1, 0] := rfl
example : d = !₂[1 / 2, -(√3 / 2)] := rfl
example : dist a d ≠ 1 := dist_ad_ne

-- five unit pairs, and no four points are pairwise at distance `1`
example : unitDistNum ({a, b, c, d} : Finset ℝ²) = 5 := unitDistNum_abcd
example : Erdos90.maxUnitDistances 4 = 5 := maxUnitDistances_four
example {x y z w : ℝ²} (hxy : dist x y = 1) (hxz : dist x z = 1) (hxw : dist x w = 1)
    (hyz : dist y z = 1) (hyw : dist y w = 1) (hzw : dist z w = 1) : False :=
  not_four_unit hxy hxz hxw hyz hyw hzw

-- the rigid motion sends the rhombus onto any other four points with five unit pairs
example {p q r s : ℝ²} (hqr : dist q r = 1) (hpq : dist p q = 1) (hpr : dist p r = 1)
    (hsq : dist s q = 1) (hsr : dist s r = 1) (hps : p ≠ s) :
    ∃ f : ℝ² ≃ᵢ ℝ², f a = p ∧ f b = q ∧ f c = r ∧ f d = s :=
  exists_rig hqr hpq hpr hsq hsr hps

/--
info: 'ErdosSwarm.Results.erdos_668_variants_four_points' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_668_variants_four_points

/--
info: 'ErdosSwarm.Results.erdos_668_parts_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_668_parts_ii

/--
info: 'ErdosSwarm.Erdos668.maxUnitDistances_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos668.maxUnitDistances_four
