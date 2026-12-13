import ErdosSwarm

/-!
Fixture for Erdős #501, `variants.gladysz_size2` (Gładysz 1962): if every `A x` (`x : ℝ`) is
closed with Lebesgue measure `< 1`, then two distinct reals `x, y` have `x ∉ A y` and `y ∉ A x`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.gladysz_size2 :=
  ErdosSwarm.Results.erdos_501_variants_gladysz_size2

/-- The module theorem has the same type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.gladysz_size2 :=
  ErdosSwarm.Erdos501.gladysz_size2

open Set MeasureTheory

namespace Erdos501

-- the FC statement, token for token (FC 501.lean:153-157, inside `namespace Erdos501`
-- under `open Set MeasureTheory`)
example :
    ∀ (A : ℝ → Set ℝ),
      (∀ x, IsClosed (A x)) →
      (∀ x, volume (A x) < 1) →
      ∃ X : Set ℝ, 2 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ A y) :=
  ErdosSwarm.Results.erdos_501_variants_gladysz_size2

end Erdos501

-- instance: the closed intervals `A x = [x - 1/4, x + 1/4]` (measure `1/2`) have an
-- independent pair
example : ∃ X : Set ℝ, 2 ≤ X.ncard ∧
    X.Pairwise (fun x y => x ∉ Icc (y - 1 / 4) (y + 1 / 4)) :=
  ErdosSwarm.Results.erdos_501_variants_gladysz_size2 (fun x => Icc (x - 1 / 4) (x + 1 / 4))
    (fun _ => isClosed_Icc)
    (fun x => by
      rw [Real.volume_Icc, ENNReal.ofReal_lt_one]
      linarith)

-- instance: closed null sets, e.g. `A x = {x + 1}`
example : ∃ X : Set ℝ, 2 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ ({y + 1} : Set ℝ)) :=
  ErdosSwarm.Results.erdos_501_variants_gladysz_size2 (fun x => {x + 1})
    (fun _ => isClosed_singleton)
    (fun _ => by rw [Real.volume_singleton]; exact zero_lt_one)

/--
info: 'ErdosSwarm.Results.erdos_501_variants_gladysz_size2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_501_variants_gladysz_size2
