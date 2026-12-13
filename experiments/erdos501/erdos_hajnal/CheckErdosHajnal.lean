import ErdosSwarm

/-!
Fixture for Erdős #501, `variants.erdosHajnal_finite` (Erdős–Hajnal 1960): if every `A x`
(`x : ℝ`) is bounded with Lebesgue outer measure `< 1`, then for every `n` some finite set of at
least `n` reals has `x ∉ A y` for all distinct `x, y` in it.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.erdosHajnal_finite :=
  ErdosSwarm.Results.erdos_501_variants_erdosHajnal_finite

/-- The module theorem has the same type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.erdosHajnal_finite :=
  ErdosSwarm.Erdos501.erdosHajnal_finite

open Set MeasureTheory

namespace Erdos501

-- the FC statement, token for token (FC 501.lean:88-92, inside `namespace Erdos501`
-- under `open Set MeasureTheory`)
example :
    ∀ (n : ℕ) (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) →
      (∀ x, volume.toOuterMeasure (A x) < 1) →
      ∃ X : Finset ℝ, n ≤ X.card ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y) :=
  ErdosSwarm.Results.erdos_501_variants_erdosHajnal_finite

end Erdos501

-- instance: the intervals `A x = [x - 1/4, x + 1/4]` (outer measure `1/2`) have an independent
-- set of 5 reals
example : ∃ X : Finset ℝ, 5 ≤ X.card ∧
    (X : Set ℝ).Pairwise (fun x y => x ∉ Icc (y - 1 / 4) (y + 1 / 4)) :=
  ErdosSwarm.Results.erdos_501_variants_erdosHajnal_finite 5
    (fun x => Icc (x - 1 / 4) (x + 1 / 4))
    (fun _ => Metric.isBounded_Icc _ _)
    (fun x => by
      rw [Measure.toOuterMeasure_apply, Real.volume_Icc, ENNReal.ofReal_lt_one]
      linarith)

-- the strong form: exactly `k` points, all above a given bound, from only `BddAbove` and
-- outer measure `≤ 1` (here `A x = {0} ∪ [x, x + 1]`, of outer measure exactly `1`)
example : ∃ X : Finset ℝ, X.card = 7 ∧
    (X : Set ℝ).Pairwise (fun x y => x ∉ ({0} ∪ Icc y (y + 1) : Set ℝ)) ∧ ∀ x ∈ X, 100 < x :=
  ErdosSwarm.Erdos501.exists_indep_above (fun x => {0} ∪ Icc x (x + 1))
    (fun x => (bddAbove_singleton.union bddAbove_Icc))
    (fun x => by
      refine (measure_union_le _ _).trans ?_
      rw [Real.volume_singleton, Real.volume_Icc, zero_add]
      simp)
    7 100

/--
info: 'ErdosSwarm.Results.erdos_501_variants_erdosHajnal_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_501_variants_erdosHajnal_finite

/--
info: 'ErdosSwarm.Erdos501.exists_indep_above' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos501.exists_indep_above
