import ErdosSwarm.Erdos530Lift

/-!
# Graphs over Sidon sets (Erdős Problem 530)

The map `x ↦ (x, f x)` is a section of the additive first projection for every function `f`.
-/

namespace ErdosSwarm

/-- The graph of any function on a Sidon set is Sidon in the product. -/
theorem isSidon_graphOn {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {A : Set M} (hA : IsSidon A) (f : M → N) : IsSidon (A.graphOn f) :=
  Erdos530.isSidon_image_of_section (AddMonoidHom.fst M N) (fun x => (x, f x))
    (fun _ _ => rfl) hA

end ErdosSwarm
