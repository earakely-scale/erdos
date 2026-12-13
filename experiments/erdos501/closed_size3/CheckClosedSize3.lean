import ErdosSwarm

/-!
Fixture for Erdős #501, `variants.closed_size3`: if every `A x` (`x : ℝ`) is closed with
Lebesgue measure `< 1`, then some three distinct reals are pairwise independent
(`x ∉ A y` for distinct `x, y` of the set).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.closed_size3 :=
  ErdosSwarm.Results.erdos_501_variants_closed_size3

/-- The module theorem has the same type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.closed_size3 :=
  ErdosSwarm.Erdos501.closed_size3

open Set MeasureTheory

namespace Erdos501

-- the FC statement, token for token (FC 501.lean:121-125, inside `namespace Erdos501`
-- under `open Set MeasureTheory`)
example :
    ∀ (A : ℝ → Set ℝ),
      (∀ x, IsClosed (A x)) →
      (∀ x, volume (A x) < 1) →
      ∃ X : Set ℝ, 3 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ A y) :=
  ErdosSwarm.Results.erdos_501_variants_closed_size3

end Erdos501

-- instance: the closed intervals `A x = [x - 1/4, x + 1/4]` (measure `1/2`) have an
-- independent triple
example : ∃ X : Set ℝ, 3 ≤ X.ncard ∧
    X.Pairwise (fun x y => x ∉ Icc (y - 1 / 4) (y + 1 / 4)) :=
  ErdosSwarm.Results.erdos_501_variants_closed_size3 (fun x => Icc (x - 1 / 4) (x + 1 / 4))
    (fun _ => isClosed_Icc)
    (fun x => by
      rw [Real.volume_Icc, ENNReal.ofReal_lt_one]
      linarith)

-- instance: closed null sets, e.g. `A x = {x + 1}`
example : ∃ X : Set ℝ, 3 ≤ X.ncard ∧ X.Pairwise (fun x y => x ∉ ({y + 1} : Set ℝ)) :=
  ErdosSwarm.Results.erdos_501_variants_closed_size3 (fun x => {x + 1})
    (fun _ => isClosed_singleton)
    (fun _ => by rw [Real.volume_singleton]; exact zero_lt_one)

-- the pair lemma for an arbitrary set: `(0, 3)` (measure `3 > 2`) contains an independent
-- pair for `A x = [x - 1/2, x + 1/2]`
example : ∃ x ∈ Ioo (0 : ℝ) 3, ∃ y ∈ Ioo (0 : ℝ) 3, x ≠ y ∧
    y ∉ Icc (x - 1 / 2) (x + 1 / 2) ∧ x ∉ Icc (y - 1 / 2) (y + 1 / 2) := by
  by_contra! h
  have h2 := ErdosSwarm.Erdos501.volume_le_two (fun x => Icc (x - 1 / 2) (x + 1 / 2))
    (fun _ => isClosed_Icc)
    (fun x => by rw [Real.volume_Icc]; norm_num)
    (S := Ioo 0 3) (by simp [Real.volume_Ioo])
    (fun x hx y hy hxy hyx => by
      by_contra hxy'
      exact hxy' (h x hx y hy hxy hyx))
  rw [Real.volume_Ioo] at h2
  norm_num at h2

/--
info: 'ErdosSwarm.Results.erdos_501_variants_closed_size3' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_501_variants_closed_size3

/--
info: 'ErdosSwarm.Erdos501.volume_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos501.volume_le_two
