import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Directed unions of Sidon sets (Erdős Problem 530)

Directedness puts the four summands of any equal-sum equation in a single
member of the family, where the Sidon property applies.
-/

namespace ErdosSwarm

/-- The union of a family of Sidon sets directed by inclusion is Sidon. -/
theorem isSidon_iUnion_of_directed {ι M : Type*} [Nonempty ι] [AddCommMonoid M]
    {S : ι → Set M} (hS : Directed (· ⊆ ·) S) (h : ∀ i, IsSidon (S i)) :
    IsSidon (⋃ i, S i) := by
  intro a ha b hb c hc d hd heq
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k, hck⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l, hdl⟩ := Set.mem_iUnion.mp hd
  obtain ⟨p, hip, hkp⟩ := hS i k
  obtain ⟨q, hjq, hlq⟩ := hS j l
  obtain ⟨r, hpr, hqr⟩ := hS p q
  exact h r a (hpr (hip hai)) b (hqr (hjq hbj)) c (hpr (hkp hck)) d (hqr (hlq hdl)) heq

end ErdosSwarm
