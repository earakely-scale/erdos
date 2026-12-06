import ErdosSwarm

/-! Root-import checks for the retained collision criterion for Erdős problem 955. -/

namespace CheckRetainedCollisions

open Finset Filter ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private abbrev Q (X : ℕ) (E : Finset ℕ) : ℕ :=
  let U := Ioc 0 X \ E
  ∑ a ∈ U.image s, (U.filter fun n => s n = a).card ^ 2

private abbrev CollisionCriterion : Prop :=
  ∀ η > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    ∃ E : Finset ℕ, E ⊆ Ioc 0 X ∧ (E.card : ℝ) ≤ η * X ∧ (Q X E : ℝ) ≤ C * X

example (h : type_of% @_root_.Erdos955.erdos_955) : CollisionCriterion :=
  erdos_955_iff_retainedCollisionBound.mp h

example (h : CollisionCriterion) : type_of% @_root_.Erdos955.erdos_955 :=
  erdos_955_iff_retainedCollisionBound.mpr h

example (E : Finset ℕ) : Q 0 E = 0 := by simp [Q]

-- The endpoint contributes output 16. The fibre over 1 contributes 5².
example : s 12 = 16 ∧ (Ioc 0 12).image s = {0, 1, 3, 4, 6, 7, 8, 16} ∧
    Q 12 ∅ = 32 := by decide +kernel

-- Deleting input 2 leaves four members of the fibre over 1.
example : ((Ioc 0 12 \ {2}).filter fun n => s n = 1) = {3, 5, 7, 11} ∧
    Q 12 {2} = 23 := by decide +kernel

#print axioms card_preimage_sq_le_card_mul_aliquotCollisionCount
#print axioms erdos_955_iff_retainedCollisionBound

end CheckRetainedCollisions
