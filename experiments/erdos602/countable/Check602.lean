import ErdosSwarm
import ErdosSwarm.Results

/-!
# Fixture for `ErdosSwarm.Erdos602Countable`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos602/countable/Check602.lean`

FC `602.lean`'s `erdos_602.variants.countable_index`, restated token for token and checked against
`type_of%` by `rfl`; the Results export; the stronger form without the intersection hypotheses; and
the axioms, pinned.
-/

namespace Erdos602

universe u

-- FC's `Type*` is pinned to `Type u` on both sides.
example : (type_of% @Erdos602.erdos_602.variants.countable_index.{u}) =
    ∀ {α : Type u} (A : ℕ → Set α),
      (∀ i, (A i).Countable ∧ (A i).Infinite) →
      (∀ i j, i ≠ j → (A i ∩ A j).Finite) →
      (∀ i j, i ≠ j → Set.ncard (A i ∩ A j) ≠ 1) →
      HasPropertyB ℕ A := rfl

example : type_of% @Erdos602.erdos_602.variants.countable_index :=
  ErdosSwarm.Results.erdos_602_variants_countable_index

-- Only infiniteness is used: no countability, no condition on intersections.
example {α : Type u} (A : ℕ → Set α) (hA : ∀ i, (A i).Infinite) : HasPropertyB ℕ A :=
  ErdosSwarm.Erdos602.hasPropertyB_of_infinite A hA

-- A family with infinite pairwise intersections (excluded by FC's hypotheses) is covered too.
example : HasPropertyB ℕ (fun i : ℕ => {0} ∪ Set.Ioi i) :=
  ErdosSwarm.Erdos602.hasPropertyB_of_infinite _ fun i =>
    (Set.Ioi_infinite i).mono Set.subset_union_right

end Erdos602

/--
info: 'ErdosSwarm.Results.erdos_602_variants_countable_index' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_602_variants_countable_index
