import ErdosSwarm.Erdos530SidonThreeAP

/-!
# Sidon sets in groups of exponent two (Erdős Problem 530)

The Sidon condition allows repeated summands. Since every double is zero,
two distinct elements would give two different pairs with the same sum.
-/

namespace ErdosSwarm

/-- If every element doubles to zero, a set is Sidon exactly when it has at most one element. -/
theorem isSidon_iff_subsingleton_of_add_self {G : Type*} [AddCommGroup G]
    (hG : ∀ x : G, x + x = 0) {A : Set G} : IsSidon A ↔ A.Subsingleton := by
  constructor
  · intro h a ha b hb
    have hpair := h a ha b hb a ha b hb ((hG a).trans (hG b).symm)
    exact hpair.elim And.left And.left
  · intro h _ ha _ hb _ hc _ hd _
    exact Or.inl ⟨h ha hb, h hc hd⟩

end ErdosSwarm
