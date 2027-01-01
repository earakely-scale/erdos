import ErdosSwarm

/-! The marking estimate only uses the spread tests in the indicated range. -/

open Finset ErdosSwarm.Erdos20.Mark
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {F E : Finset β} {a : β} {s b r : ℕ}

example (hb : 1 ≤ b) (hu : b ≤ 2 * s)
    (hT : ∀ S : Finset α, s ≤ S.card → S.card < b →
      (16 * Fintype.card β) ^ S.card * #{A ∈ T | S ⊆ A} < T.card)
    (hc : Closed T Ω) (hs : 1 ≤ s) (ha : a ∉ F) :
    4 * s * #{p ∈ Ω ×ˢ T | Good T p.1 F b p.2 ∧ ¬ Good T p.1 (insert a F) s p.2}
      ≤ Ω.card * T.card :=
  step_between hb hu hT hc hs ha

example (hr : 1 ≤ r)
    (hT : ∀ S : Finset α, S.Nonempty → S.card < r →
      (16 * Fintype.card β) ^ S.card * #{A ∈ T | S ⊆ A} < T.card)
    (hc : Closed T Ω) (hd : Disjoint E F) (hs : 1 ≤ s)
    (initial : 2 * (s * 2 ^ E.card) *
      #{p ∈ Ω ×ˢ T | ¬ Good T p.1 F (min r (s * 2 ^ E.card)) p.2} ≤ Ω.card * T.card) :
    2 * s * #{p ∈ Ω ×ˢ T | ¬ Good T p.1 (E ∪ F) (min r s) p.2} ≤ Ω.card * T.card :=
  capped_iterate hr hT hc hd hs initial

example (C : ℕ) : SpreadBelow C 1 T :=
  fun _ h small => (small.not_ge (card_pos.mpr h)).elim

/-- At cutoff one the iteration needs no spread hypothesis. -/
example (hc : Closed T Ω) (hd : Disjoint E F)
    (initial : 2 * 2 ^ E.card *
      #{p ∈ Ω ×ˢ T | ¬ Good T p.1 F 1 p.2} ≤ Ω.card * T.card) :
    2 * #{p ∈ Ω ×ˢ T | ¬ Good T p.1 (E ∪ F) 1 p.2} ≤ Ω.card * T.card := by
  have h := capped_iterate (r := 1) (s := 1) le_rfl
    (fun _ h small => (small.not_ge (card_pos.mpr h)).elim) hc hd le_rfl
    (by simpa [Nat.min_eq_left Nat.one_le_two_pow] using initial)
  simpa using h

example (hT : SpreadBelow (16 * Fintype.card β) 3 T) (hc : Closed T Ω)
    (hd : Disjoint E F) (he : E.card = 2)
    (initial : 8 * #{p ∈ Ω ×ˢ T | ¬ Good T p.1 F 3 p.2} ≤ Ω.card * T.card) :
    2 * #{p ∈ Ω ×ˢ T | ¬ Good T p.1 (E ∪ F) 1 p.2} ≤ Ω.card * T.card :=
  capped_iterate (by decide : 1 ≤ 3) hT hc hd (by decide : 1 ≤ 1) (by rw [he]; exact initial)

#print axioms step_between_hits
#print axioms step_between
#print axioms capped_iterate
