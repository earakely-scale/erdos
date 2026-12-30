import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Basic

/-!
# Images of Sidon sets under injective homomorphisms (Erdős Problem 530)

An injective additive homomorphism carries equal pair sums to equal pair sums and back,
so a set is Sidon exactly when its image is. In an integral domain this applies to
multiplication by any nonzero element.
-/

namespace ErdosSwarm

/-- An injective additive homomorphism preserves and reflects the Sidon property. -/
theorem isSidon_image_iff_of_injective {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (hf : Function.Injective f) {A : Set M} :
    IsSidon (f '' A) ↔ IsSidon A := by
  simp only [IsSidon, Set.forall_mem_image, ← map_add, hf.eq_iff]

/-- In an integral domain, dilation by a nonzero element preserves and reflects the
Sidon property. -/
theorem isSidon_image_mul_left_iff {R : Type*} [CommRing R] [IsDomain R] {c : R} (hc : c ≠ 0)
    {A : Set R} : IsSidon ((c * ·) '' A) ↔ IsSidon A :=
  isSidon_image_iff_of_injective (AddMonoidHom.mulLeft c) (mul_right_injective₀ hc)

end ErdosSwarm
