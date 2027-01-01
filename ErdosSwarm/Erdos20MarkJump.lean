import ErdosSwarm.Erdos20MarkStep

/-!
# A one-color estimate from local intersections

Recolor a label A with color a. In the resulting coloring, pick any member
B colored entirely with a. Before recoloring, every point of B missing
color a belonged to A. If A failed at threshold s, at least s points were
missing, so the local overlap bound limits how many labels could yield
the same coloring.
-/

namespace ErdosSwarm.Erdos20

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {T : Finset (Finset α)} {Ω : Finset (α → β)} {s D n : ℕ}

/-- Count B itself if it has at least s points. -/
def FewOverlaps (s D : ℕ) (T : Finset (Finset α)) : Prop :=
  ∀ B ∈ T, #{A ∈ T | s ≤ (A ∩ B).card} ≤ D

theorem FewOverlaps.of_pairwise
    (h : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → (A ∩ B).card < s) : FewOverlaps s 1 T := by
  intro B hb
  apply card_le_one.mpr
  have eq (A) (ha : A ∈ T.filter fun A => s ≤ (A ∩ B).card) : A = B := by
    obtain ⟨ht, he⟩ := mem_filter.mp ha
    by_contra ne
    exact he.not_gt (h A ht B hb ne)
  exact fun A ha C hc => (eq A ha).trans (eq C hc).symm

namespace Mark

/-- Undo the overwrite on A with a choice of the original colors on A. -/
private noncomputable def restore [Fintype β] (f : α → β) (A : Finset α) :=
  univ.image fun u : ↥A → β => ((fun x => if h : x ∈ A then u ⟨x, h⟩ else f x), A)

/-- Charge failures only to colorings in which some member has color a throughout. -/
theorem jump_hits [Fintype β] (hc : Closed T Ω) (a : β)
    (hu : ∀ A ∈ T, A.card ≤ n) (hd : FewOverlaps s D T) :
    #{p ∈ Ω ×ˢ T | ¬ Good T p.1 {a} s p.2} ≤
      #{f ∈ Ω | ∃ B ∈ T, ∀ x ∈ B, f x ∈ ({a} : Finset β)} * D * Fintype.card β ^ n := by
  let paint (p : (α → β) × Finset α) := mark p.1 p.2 a
  rw [mul_assoc, mul_comm _ (D * _)]
  refine card_le_mul_card_image_of_maps_to (f := paint) ?_ _ ?_
  · rintro ⟨g, A⟩ hp
    obtain ⟨hg, ha⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨hc g hg A ha A Subset.rfl a,
      A, ha, fun x hx => by simp [paint, mark, hx]⟩
  intro f hf
  obtain ⟨B, hb, mono⟩ := (mem_filter.mp hf).2
  let labels := T.filter fun A => s ≤ (A ∩ B).card
  -- A single witness B works for every input mapping to f.
  refine le_trans (b := (labels.biUnion (restore f)).card) (card_le_card ?_) ?_
  · rintro ⟨g, A⟩ hp
    obtain ⟨hp', he⟩ := mem_filter.mp hp
    obtain ⟨hm, bad⟩ := mem_filter.mp hp'
    have ha := (mem_product.mp hm).2
    change mark g A a = f at he
    subst f
    have sub : rest g {a} B ⊆ A ∩ B := by
      intro x hx
      obtain ⟨hB, hn⟩ := mem_filter.mp hx
      refine mem_inter.mpr ⟨?_, hB⟩
      by_contra h
      exact hn (by simpa [mark, h] using mono x hB)
    have keep : A ∈ labels := by
      refine mem_filter.mpr ⟨ha, le_of_not_gt fun lt => bad ?_⟩
      exact ⟨B, hb, (card_le_card sub).trans_lt lt, sub.trans inter_subset_left⟩
    refine mem_biUnion.mpr ⟨A, keep, mem_image.mpr
      ⟨fun x => g x.val, mem_univ _, Prod.ext ?_ rfl⟩⟩
    funext x
    by_cases hx : x ∈ A <;> simp [mark, hx]
  · refine (card_biUnion_le_card_mul labels (restore f) (Fintype.card β ^ n) ?_).trans
      (Nat.mul_le_mul_right _ (hd B hb))
    intro A ha
    apply card_image_le.trans
    rw [card_univ, Fintype.card_fun, Fintype.card_coe]
    have : Nonempty β := ⟨a⟩
    exact Nat.pow_le_pow_right Fintype.card_pos (hu A (mem_filter.mp ha).1)

/-- One-color failure bound for bounded-size families, without a spread assumption. -/
theorem jump [Fintype β] (hc : Closed T Ω) (a : β)
    (hu : ∀ A ∈ T, A.card ≤ n) (hd : FewOverlaps s D T) :
    #{p ∈ Ω ×ˢ T | ¬ Good T p.1 {a} s p.2} ≤ Ω.card * D * Fintype.card β ^ n :=
  (jump_hits hc a hu hd).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_filter_le _ _)))

end Mark
end ErdosSwarm.Erdos20
