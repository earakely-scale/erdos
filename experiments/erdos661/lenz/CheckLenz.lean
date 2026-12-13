import ErdosSwarm

/-!
Fixture for Erdős #661, `variants.lenz`: in `ℝ⁴` there are, for every `n`, disjoint `n`-point
sets `A`, `B` with `dist x y = 1` for all `x ∈ A`, `y ∈ B` (Lenz). Run from the repository root
with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos661

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos661.erdos_661.variants.lenz :=
  ErdosSwarm.Results.erdos_661_variants_lenz

example : type_of% @_root_.Erdos661.erdos_661.variants.lenz :=
  ErdosSwarm.Erdos661.lenz

namespace Erdos661

open Filter Finset EuclideanGeometry

-- the FC statement, token for token (FC 661.lean:138-140, inside `namespace Erdos661`)
example (n : ℕ) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 4)), #A = n ∧ #B = n ∧ Disjoint A B ∧
      ∀ x ∈ A, ∀ y ∈ B, dist x y = 1 :=
  ErdosSwarm.Results.erdos_661_variants_lenz n

end Erdos661

open Finset

-- the construction: Lenz's `2n` points from `Erdos1085Lenz` with `p = 2` circles
example (n k : ℕ) : P n k = ErdosSwarm.Erdos1085.pt 4 2 (2 * n) k := rfl
example (n : ℕ) : #(lenzA n) = n := card_lenzA n
example (n : ℕ) : #(lenzB n) = n := card_lenzB n
example (n : ℕ) : Disjoint (lenzA n) (lenzB n) := disjoint_lenzA_lenzB n

-- the only cross distance is `1`, so `minimalCrossDistances ℝ⁴ n = 1` for `n ≥ 1`
example : _root_.Erdos661.crossDistanceSet (lenzA 3) (lenzB 3) = {1} :=
  crossDistanceSet_lenz (by norm_num)
example (n : ℕ) (hn : 0 < n) :
    _root_.Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 4)) n = 1 :=
  minimalCrossDistances_eq_one hn

/-- info: 'ErdosSwarm.Erdos661.lenz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos661.lenz

/-- info: 'ErdosSwarm.Erdos661.minimalCrossDistances_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos661.minimalCrossDistances_eq_one

/-- info: 'ErdosSwarm.Results.erdos_661_variants_lenz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_661_variants_lenz
