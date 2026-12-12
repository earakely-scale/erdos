import ErdosSwarm

/-!
# Check: Erdős #652, `erdos_652.variants.product`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos652/CheckProduct.lean`
-/

-- The FC statement, taken verbatim by `type_of%`, from the Results export and the module.
example : type_of% @_root_.Erdos652.erdos_652.variants.product :=
  ErdosSwarm.Results.erdos_652_variants_product

example : type_of% @_root_.Erdos652.erdos_652.variants.product :=
  ErdosSwarm.Erdos652.product

-- The same statement, written out token for token as in FC 652.lean:83-87.
section Literal

open scoped EuclideanGeometry

namespace Erdos652

example : ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
    ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
      c * points.card ≤
        (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q :=
  ErdosSwarm.Results.erdos_652_variants_product

end Erdos652

end Literal

section Cases

open scoped EuclideanGeometry
open ErdosSwarm.Erdos652

-- The explicit constant `c = 1/4` and the sharper count `|P| ≤ 2 R(p) R(q) + 2`.
example (points : Finset ℝ²) (p q : ℝ²) (hp : p ∈ points) (hq : q ∈ points) (hpq : p ≠ q) :
    (1 / 4 : ℝ) * points.card ≤
      (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  have h := card_le_two_mul_add_two points hp hq hpq
  have h1 := one_le_distinctDistancesFrom points hq hpq
  have h2 := one_le_distinctDistancesFrom points hp hpq.symm
  have h3 : (points.card : ℝ) ≤ 2 * ((distinctDistancesFrom points p : ℝ) *
      distinctDistancesFrom points q) + 2 := by exact_mod_cast h
  have h4 : (1 : ℝ) ≤ distinctDistancesFrom points p := by exact_mod_cast h1
  have h5 : (1 : ℝ) ≤ distinctDistancesFrom points q := by exact_mod_cast h2
  nlinarith

-- Two circles with distinct centres share at most two points.
example (p q : ℝ²) (hpq : p ≠ q) (T : Finset ℝ²) (hT : ∀ x ∈ T, dist x p = 1 ∧ dist x q = 1) :
    T.card ≤ 2 :=
  card_le_two_of_dist_eq hpq T hT

-- An instance: the two points `(0,0)` and `(1,0)` alone, where `R = 1` for both and
-- `|P| = 2 = 2·1·1 + 0`; the bound gives `2 ≤ 2·1·1 + 2`.
example : ({!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]} : Finset ℝ²).card ≤
    2 * (distinctDistancesFrom {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]} !₂[(0 : ℝ), 0] *
      distinctDistancesFrom {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]} !₂[(1 : ℝ), 0]) + 2 := by
  have hne : (!₂[(0 : ℝ), 0] : ℝ²) ≠ !₂[(1 : ℝ), 0] := by
    intro h
    have := congrArg (fun v : ℝ² => v 0) h
    simp at this
  exact card_le_two_mul_add_two _ (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne

end Cases

-- Only the three permitted axioms.
/--
info: 'ErdosSwarm.Results.erdos_652_variants_product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_652_variants_product

/--
info: 'ErdosSwarm.Erdos652.product' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos652.product
