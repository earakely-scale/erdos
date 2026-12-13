import ErdosSwarm

/-!
Fixture for Erdős #501, `variants.hechler_CH` (Hechler 1972): assuming CH (`ℵ₁ = 𝔠`), some
family `A : ℝ → Set ℝ` of bounded sets of Lebesgue outer measure `< 1` has no infinite set `X`
with `x ∉ A y` for all distinct `x, y ∈ X`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.hechler_CH :=
  ErdosSwarm.Results.erdos_501_variants_hechler_CH

/-- The module theorem has the same type. -/
example : type_of% @_root_.Erdos501.erdos_501.variants.hechler_CH :=
  ErdosSwarm.Erdos501.hechler_CH

open Set MeasureTheory
open scoped Cardinal ENNReal

namespace Erdos501

-- the FC statement, token for token (FC 501.lean:102-108, inside `namespace Erdos501`
-- under `open Set MeasureTheory` and `open scoped Cardinal ENNReal`)
example :
    (ℵ₁ = 𝔠) →
    ∃ (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) ∧
      (∀ x, volume.toOuterMeasure (A x) < 1) ∧
      ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y) :=
  ErdosSwarm.Results.erdos_501_variants_hechler_CH

end Erdos501

-- the combinatorial half needs no CH: for any well-order of `ℝ` (here Mathlib's
-- `WellOrderingRel`), Hechler's sets are bounded and have no infinite independent set
example : (∀ x, Bornology.IsBounded (ErdosSwarm.Erdos501.hechlerFamily WellOrderingRel x)) ∧
    ¬ ∃ X : Set ℝ, X.Infinite ∧
      X.Pairwise (fun x y => x ∉ ErdosSwarm.Erdos501.hechlerFamily WellOrderingRel y) :=
  ⟨ErdosSwarm.Erdos501.hechlerFamily_isBounded WellOrderingRel,
    ErdosSwarm.Erdos501.hechlerFamily_no_infinite_indep WellOrderingRel⟩

-- under CH some well-order of `ℝ` has countable initial segments (this is where CH enters)
example (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) :
    ∃ (r : ℝ → ℝ → Prop) (_ : IsWellOrder ℝ r), ∀ x, {y | r y x}.Countable :=
  ErdosSwarm.Erdos501.exists_wellOrder_countable_segments hCH

-- contrast with the accepted Erdős–Hajnal theorem: under CH, one family has arbitrarily large
-- finite independent sets but no infinite one
example (hCH : (ℵ₁ : Cardinal.{0}) = 𝔠) : ∃ A : ℝ → Set ℝ,
    (∀ n : ℕ, ∃ X : Finset ℝ, n ≤ X.card ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y)) ∧
      ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y) := by
  obtain ⟨A, hb, hm, hno⟩ := ErdosSwarm.Results.erdos_501_variants_hechler_CH hCH
  exact ⟨A, fun n => ErdosSwarm.Results.erdos_501_variants_erdosHajnal_finite n A hb hm, hno⟩

/--
info: 'ErdosSwarm.Results.erdos_501_variants_hechler_CH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_501_variants_hechler_CH

/--
info: 'ErdosSwarm.Erdos501.hechlerFamily_no_infinite_indep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos501.hechlerFamily_no_infinite_indep
