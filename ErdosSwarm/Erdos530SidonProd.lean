import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Rectangles in Sidon sets (Erdős Problem 530)

The two diagonals of a rectangle give distinct pairs of corners with the same sum.
-/

namespace ErdosSwarm

/-- A Cartesian product fails the Sidon property if each factor has two distinct elements. -/
theorem not_isSidon_prod {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    {A : Set G} {B : Set H} (hA : A.Nontrivial) (hB : B.Nontrivial) :
    ¬ IsSidon (A ×ˢ B) := by
  obtain ⟨a, ha, a', ha', haa⟩ := hA
  obtain ⟨b, hb, b', hb', hbb⟩ := hB
  have heq : (a, b) + (a', b') = (a, b') + (a', b) := Prod.ext rfl (add_comm b b')
  intro h
  rcases h (a, b) ⟨ha, hb⟩ (a, b') ⟨ha, hb'⟩ (a', b') ⟨ha', hb'⟩ (a', b) ⟨ha', hb⟩ heq with
    ⟨he, _⟩ | ⟨he, _⟩
  · exact hbb (congrArg Prod.snd he)
  · exact haa (congrArg Prod.fst he)

end ErdosSwarm
