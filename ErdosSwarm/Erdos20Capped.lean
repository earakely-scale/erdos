import ErdosSwarm.Erdos20MarkStep

/-!
# Marking after an initial reduction

Only the sizes strictly below the initial cutoff require a spread
hypothesis. The cutoff need not be a power of two.
-/

namespace ErdosSwarm.Erdos20.Mark

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {F E : Finset β} {r s : ℕ}

/-- Test spread only on nonempty sets of size less than r. -/
def SpreadBelow (C r : ℕ) (T : Finset (Finset α)) : Prop :=
  ∀ S : Finset α, S.Nonempty → S.card < r → C ^ S.card * #{A ∈ T | S ⊆ A} < T.card

/-- A palette F is already marked. Each extra color halves the target
threshold until the last step reaches s. -/
theorem capped_iterate (hr : 1 ≤ r)
    (hT : SpreadBelow (16 * Fintype.card β) r T) (hc : Closed T Ω)
    (hd : Disjoint E F) (hs : 1 ≤ s)
    (initial : 2 * (s * 2 ^ E.card) *
      #{p ∈ Ω ×ˢ T | ¬ Good T p.1 F (min r (s * 2 ^ E.card)) p.2} ≤ Ω.card * T.card) :
    2 * s * #{p ∈ Ω ×ˢ T | ¬ Good T p.1 (E ∪ F) (min r s) p.2} ≤ Ω.card * T.card := by
  induction E using Finset.induction_on generalizing s with
  | empty => simpa using initial
  | @insert a E ha ih =>
    rw [card_insert_of_notMem ha, show s * 2 ^ (E.card + 1) = 2 * s * 2 ^ E.card by ring] at initial
    obtain ⟨out, dis⟩ := disjoint_insert_left.mp hd
    have old := ih dis (s := 2 * s) (by omega) initial
    rw [insert_union]
    let P := Ω ×ˢ T
    let Q (p : (α → β) × Finset α) := Good T p.1 (E ∪ F) (min r (2 * s)) p.2
    let R (p : (α → β) × Finset α) := ¬ Good T p.1 (insert a (E ∪ F)) (min r s) p.2
    have fresh : 4 * s * (P.filter fun p => Q p ∧ R p).card ≤ Ω.card * T.card := by
      by_cases h : s ≤ r
      · unfold R
        rw [min_eq_right h]
        exact step_between (by omega : 1 ≤ min r (2 * s)) (min_le_right _ _)
          (fun S lo hi => hT S (card_pos.mp (hs.trans lo)) (hi.trans_le (min_le_left _ _)))
          hc hs (by simp [ha, out])
      have emp : (P.filter fun p => Q p ∧ R p) = ∅ := by
        apply filter_eq_empty_iff.mpr
        rintro p _ ⟨⟨B, hb, small, sub⟩, bad⟩
        have mono : rest p.1 (insert a (E ∪ F)) B ⊆ rest p.1 (E ∪ F) B := fun x hx =>
          mem_filter.mpr ⟨(mem_filter.mp hx).1, fun e => (mem_filter.mp hx).2 (mem_insert_of_mem e)⟩
        exact bad ⟨B, hb, (card_le_card mono).trans_lt (small.trans_le (by omega)), mono.trans sub⟩
      rw [emp, card_empty, mul_zero]
      exact Nat.zero_le _
    have split : (P.filter R).card ≤ (P.filter fun p => ¬ Q p).card +
        (P.filter fun p => Q p ∧ R p).card := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro p hp
      obtain ⟨h, fail⟩ := mem_filter.mp hp
      by_cases q : Q p
      · exact mem_union_right _ (mem_filter.mpr ⟨h, q, fail⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨h, q⟩)
    have h := Nat.mul_le_mul_left (2 * s) split
    rw [mul_add] at h
    rw [show 4 * s = 2 * (2 * s) by omega] at fresh
    rw [mul_assoc 2 (2 * s)] at old fresh
    change 2 * s * (P.filter R).card ≤ _
    change 2 * (2 * s * (P.filter fun p => ¬ Q p).card) ≤ _ at old
    omega

end ErdosSwarm.Erdos20.Mark
