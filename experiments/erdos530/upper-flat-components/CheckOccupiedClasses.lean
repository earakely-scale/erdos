import ErdosSwarm

/-! Check occupied classes and the lower tail under arbitrary further removals. -/

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open scoped Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

example (U : Finset ℕ) (f : ℕ → α) (b : ℝ) :
    bern U b (fun S => ((S.image f).card : ℝ)) =
      ∑ y : α, (1 - (1 - b) ^ (U.filter fun x => f x = y).card) :=
  bern_card_image U f b

example (U : Finset ℕ) (f : ℕ → α) (b t : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) :
    bern U b (fun S => if ∃ D : Finset ℕ, (((S \ D).image f).card : ℝ) + D.card + t ≤
        ∑ y : α, (1 - (1 - b) ^ (U.filter fun x => f x = y).card)
      then 1 else 0) ≤ Real.exp (-2 * t ^ 2 / U.card) :=
  bern_card_image_sdiff_tail U f hb hb' ht

example {Ω U : Finset ℕ} (hU : U ⊆ Ω) (f : ℕ → α) (p : unitInterval) (t : ℝ) (ht : 0 ≤ t) :
    (deletionLaw Ω p).real {ω | ∃ D : Finset ℕ,
      ((((U \ deleted Ω ω) \ D).image f).card : ℝ) + D.card + t ≤
        ∑ y : α, (1 - (p : ℝ) ^ (U.filter fun x => f x = y).card)} ≤
      Real.exp (-2 * t ^ 2 / U.card) :=
  prob_card_image_sdiff_tail hU f p ht

example (f : ℕ → α) :
    bern ∅ 0 (fun S => ((S.image f).card : ℝ)) = 0 := by
  simp [bern_card_image]

example (U : Finset ℕ) (f : ℕ → α) :
    bern U 1 (fun S => ((S.image f).card : ℝ)) = ((U.image f).card : ℝ) :=
  bern_one _ _

#print axioms card_image_le_sdiff_add
#print axioms bern_card_image
#print axioms bern_card_image_sdiff_tail
#print axioms prob_card_image_sdiff_tail
