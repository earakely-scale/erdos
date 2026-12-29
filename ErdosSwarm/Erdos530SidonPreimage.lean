import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Preimages of Sidon sets under injective homomorphisms (Erdős Problem 530)

An injective additive homomorphism sends equal pair sums to equal pair sums,
so a coincidence of sums in the preimage of a set gives one in the set itself.
-/

namespace ErdosSwarm

/-- The preimage of a Sidon set under an injective additive homomorphism is Sidon. -/
theorem isSidon_preimage {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (hf : Function.Injective f) {A : Set N} (hA : IsSidon A) :
    IsSidon (f ⁻¹' A) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ e
  have h := hA (f i₁) hi₁ (f j₁) hj₁ (f i₂) hi₂ (f j₂) hj₂ (by rw [← map_add, ← map_add, e])
  simpa only [hf.eq_iff] using h

end ErdosSwarm
