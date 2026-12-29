import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Sidon sets from additive images (Erdős Problem 530)

An additive map preserves equalities of pair sums. To recover the two summands
up to order from a Sidon image, injectivity on the original set suffices.
-/

namespace ErdosSwarm

theorem isSidon_of_image {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    {A : Set M} (hf : Set.InjOn f A) (hA : IsSidon (f '' A)) : IsSidon A := by
  intro a ha b hb c hc d hd e
  have he : f a + f c = f b + f d := by rw [← map_add, ← map_add, e]
  rcases hA _ (Set.mem_image_of_mem f ha) _ (Set.mem_image_of_mem f hb)
      _ (Set.mem_image_of_mem f hc) _ (Set.mem_image_of_mem f hd) he with ⟨hab, hcd⟩ | ⟨had, hcb⟩
  · exact Or.inl ⟨hf ha hb hab, hf hc hd hcd⟩
  · exact Or.inr ⟨hf ha hd had, hf hc hb hcb⟩

end ErdosSwarm
