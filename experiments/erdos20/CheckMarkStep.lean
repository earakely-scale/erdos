import ErdosSwarm

/-! Verify the one-color estimate, including the last step to an empty residual. -/

open Finset ErdosSwarm.Erdos20
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {F : Finset β} {a : β}

example (g : α → β) (r : ℕ) (A : Finset α) :
    Mark.Good T g F r A ↔
      ∃ B ∈ T, #{x ∈ B | g x ∉ F} < r ∧ (B.filter fun x => g x ∉ F) ⊆ A := Iff.rfl

example (ht : StrictSpread (16 * Fintype.card β) T)
    (hc : ∀ g ∈ Ω, ∀ A ∈ T, ∀ S ⊆ A, ∀ b, (fun x => if x ∈ S then b else g x) ∈ Ω)
    {s : ℕ} (hs : 1 ≤ s) (ha : a ∉ F) :
    4 * s * #{p ∈ Ω ×ˢ T | Mark.Good T p.1 F (2 * s) p.2 ∧
      ¬ Mark.Good T p.1 (insert a F) s p.2} ≤ Ω.card * T.card :=
  Mark.step ht hc hs ha

example (ht : StrictSpread (16 * Fintype.card β) T)
    (hc : Mark.Closed T Ω) (ha : a ∉ F) :
    4 * #{p ∈ Ω ×ˢ T | Mark.Good T p.1 F 2 p.2 ∧
      ¬ Mark.Good T p.1 (insert a F) 1 p.2} ≤ Ω.card * T.card :=
  Mark.step ht hc (s := 1) (by decide) ha

#print axioms ErdosSwarm.Erdos20.Mark.step
