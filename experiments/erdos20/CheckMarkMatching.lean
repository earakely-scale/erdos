import ErdosSwarm

/-! Mixed ranks are allowed, as is an infinite ground type. -/

open Finset ErdosSwarm.Erdos20
open scoped Classical

variable {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {k l : ℕ}

example {β : Type*} [DecidableEq β] [Fintype β] {Ω : Finset (α → β)}
    (h : StrictSpread (16 * Fintype.card β) T) (hc : Mark.Closed T Ω)
    (F : Finset β) (s : ℕ) (hs : 1 ≤ s)
    (hu : ∀ B ∈ T, B.card < s * 2 ^ F.card) :
    2 * s * #{p ∈ Ω ×ˢ T | ¬ Mark.Good T p.1 F s p.2} ≤ Ω.card * T.card :=
  Mark.iterate h hc F s hs hu

example (hk : 1 ≤ k) (hl : 1 ≤ l) (h : StrictSpread (32 * k * l) T)
    (ht : T.Nonempty) (hu : ∀ B ∈ T, B.Nonempty ∧ B.card < 2 ^ l) :
    ∃ D ⊆ T, D.card = k ∧ (D : Set (Finset α)).PairwiseDisjoint id :=
  Mark.matching hk hl h ht hu

example (hl : 1 ≤ l) (h : StrictSpread (96 * l) T)
    (ht : T.Nonempty) (hu : ∀ B ∈ T, B.Nonempty ∧ B.card < 2 ^ l) :
    ∃ D ⊆ T, D.card = 3 ∧ (D : Set (Finset α)).PairwiseDisjoint id :=
  Mark.matching (k := 3) (by decide) hl h ht hu

#print axioms ErdosSwarm.Erdos20.Mark.iterate
#print axioms ErdosSwarm.Erdos20.Mark.matching
