import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Combinatorics.Additive.Energy

/-!
# Additive energy of a finite Sidon set (Erdős Problem 530)

Every ordered pair contributes two solutions to the sum equation, one in
each order. They coincide exactly when the two summands are equal.
-/

namespace ErdosSwarm

open Finset

/-- Counting the diagonal once gives the exact additive energy of a Sidon set. -/
theorem addEnergy_self_add_card_of_isSidon {M : Type*} [AddCommMonoid M] [DecidableEq M]
    {A : Finset M} (hA : IsSidon (A : Set M)) :
    Finset.addEnergy A A + A.card = 2 * A.card ^ 2 := by
  let direct := fun p : M × M => ((p.1, p.1), (p.2, p.2))
  let swapped := fun p : M × M => ((p.1, p.2), (p.2, p.1))
  let diagonal := fun x : M => ((x, x), (x, x))
  have hsol : {q ∈ (A ×ˢ A) ×ˢ (A ×ˢ A) | q.1.1 + q.2.1 = q.1.2 + q.2.2} =
      (A ×ˢ A).image direct ∪ (A ×ˢ A).image swapped := by
    ext ⟨⟨a, b⟩, c, d⟩
    simp only [mem_filter, mem_product, mem_union, mem_image]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hc, hd⟩, heq⟩
      rcases hA a ha b hb c hc d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(a, c), ⟨ha, hc⟩, rfl⟩
      · exact Or.inr ⟨(a, c), ⟨ha, hc⟩, rfl⟩
    · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩)
      · cases h
        exact ⟨⟨⟨hx, hx⟩, hy, hy⟩, rfl⟩
      · cases h
        exact ⟨⟨⟨hx, hy⟩, hy, hx⟩, add_comm x y⟩
  have hoverlap : (A ×ˢ A).image direct ∩ (A ×ˢ A).image swapped = A.image diagonal := by
    ext q
    simp only [mem_inter, mem_image, mem_product]
    constructor
    · rintro ⟨⟨⟨x, y⟩, ⟨hx, _⟩, rfl⟩, ⟨⟨u, v⟩, _, h⟩⟩
      simp only [swapped, direct, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl, _⟩ := h
      exact ⟨_, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨(x, x), ⟨hx, hx⟩, rfl⟩, ⟨(x, x), ⟨hx, hx⟩, rfl⟩⟩
  have hd : Function.Injective direct := fun _ _ h => congrArg (fun q => (q.1.1, q.2.1)) h
  have hs : Function.Injective swapped := fun _ _ h => congrArg Prod.fst h
  have he : Function.Injective diagonal := fun _ _ h => congrArg (fun q => q.1.1) h
  rw [addEnergy, hsol]
  simpa only [hoverlap, card_image_of_injective _ he, card_image_of_injective _ hd,
    card_image_of_injective _ hs, card_product, sq, two_mul] using
    card_union_add_card_inter ((A ×ˢ A).image direct) ((A ×ˢ A).image swapped)

end ErdosSwarm
