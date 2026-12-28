import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Negating Sidon sets in Erdős problem 530

Negating both sides of a sum equality in the image gives a sum equality in the
original set. This also covers repeated summands, as in the definition in
Dohyun Park, *Every n-point real set contains a Sidon subset of size at least
(2/(3√3) − o(1))√n*, §1.
-/

namespace ErdosSwarm

/-- The image of a Sidon set under negation is Sidon. -/
theorem isSidon_neg {G : Type*} [AddCommGroup G] {A : Set G} (hA : IsSidon A) :
    IsSidon (Neg.neg '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
  rw [← neg_add, ← neg_add, neg_inj] at h
  simpa only [neg_inj] using hA a ha b hb c hc d hd h

end ErdosSwarm
