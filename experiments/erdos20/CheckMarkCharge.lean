import ErdosSwarm

/-! The step counts only colorings covering a full member after marking a. -/

open Finset ErdosSwarm.Erdos20
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {F : Finset β} {a : β}

example {s c : ℕ} (hc : 1 ≤ c) (ht : StrictSpread (c * Fintype.card β) T)
    (closed : Mark.Closed T Ω) (hs : 1 ≤ s) (ha : a ∉ F) :
    c ^ s * #{p ∈ Ω ×ˢ T | Mark.Good T p.1 F (2 * s) p.2 ∧
      ¬ Mark.Good T p.1 (insert a F) s p.2} ≤
      4 ^ (s - 1) * #{g ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, g x ∈ insert a F} * T.card :=
  Mark.step_to_hits hc ht closed hs ha

example (ht : StrictSpread (5 * Fintype.card β) T) (closed : Mark.Closed T Ω) (ha : a ∉ F) :
    5 * #{p ∈ Ω ×ˢ T | Mark.Good T p.1 F 2 p.2 ∧
      ¬ Mark.Good T p.1 (insert a F) 1 p.2} ≤
      #{g ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, g x ∈ insert a F} * T.card := by
  simpa using Mark.step_to_hits (by decide : 1 ≤ 5) ht closed (s := 1) (by decide) ha

#print axioms ErdosSwarm.Erdos20.Mark.step_to_hits
#print axioms ErdosSwarm.Erdos20.Mark.step
