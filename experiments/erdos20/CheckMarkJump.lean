import ErdosSwarm

/-! Check the first color estimate including the sharper count, pairwise case and empty family. -/

open Finset ErdosSwarm.Erdos20
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {s n D : ℕ}

example (hc : Mark.Closed T Ω) (a : β) (hu : ∀ A ∈ T, A.card ≤ n)
    (hd : FewOverlaps s D T) :
    #{p ∈ Ω ×ˢ T | ¬ Mark.Good T p.1 {a} s p.2} ≤
      #{f ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, f x ∈ ({a} : Finset β)} * D * Fintype.card β ^ n :=
  Mark.jump_hits hc a hu hd

example (hc : Mark.Closed T Ω) (a : β) (hu : ∀ A ∈ T, A.card ≤ n)
    (hd : ∀ B ∈ T, #{A ∈ T | s ≤ (A ∩ B).card} ≤ D) :
    #{p ∈ Ω ×ˢ T | ¬ Mark.Good T p.1 {a} s p.2} ≤ Ω.card * D * Fintype.card β ^ n :=
  Mark.jump hc a hu hd

example (hc : Mark.Closed T Ω) (a : β) (hu : ∀ A ∈ T, A.card ≤ n)
    (hd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card < s) :
    #{p ∈ Ω ×ˢ T | ¬ Mark.Good T p.1 {a} s p.2} ≤ Ω.card * Fintype.card β ^ n := by
  simpa only [mul_one] using Mark.jump hc a hu (FewOverlaps.of_pairwise hd)

example (a : β) :
    #{p ∈ Ω ×ˢ (∅ : Finset (Finset α)) | ¬ Mark.Good ∅ p.1 {a} s p.2} ≤ 0 := by
  have hc : Mark.Closed (∅ : Finset (Finset α)) Ω := by simp [Mark.Closed]
  have hd : FewOverlaps s 0 (∅ : Finset (Finset α)) := by simp [FewOverlaps]
  simpa only [mul_zero, zero_mul] using Mark.jump hc a (n := 0) (by simp) hd

#print axioms ErdosSwarm.Erdos20.FewOverlaps.of_pairwise
#print axioms ErdosSwarm.Erdos20.Mark.jump_hits
#print axioms ErdosSwarm.Erdos20.Mark.jump
