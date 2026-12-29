import ErdosSwarm.Erdos530ZModCount

/-!
# Nonzero differences of Sidon sets (Erdős Problem 530)

A sum equality `a + c = b + d` gives `a - b = d - c`. If this common difference
is zero, cancellation gives one pairing. Otherwise injectivity gives the other.
-/

namespace ErdosSwarm

/-- A set is Sidon exactly when each nonzero difference determines its ordered pair. -/
theorem isSidon_iff_injOn_sub {G : Type*} [AddCommGroup G] {A : Set G} :
    IsSidon A ↔ Set.InjOn (fun x : G × G => x.1 - x.2) A.offDiag := by
  refine ⟨sidon_injOn_sub_offDiag, ?_⟩
  intro hinj a ha b hb c hc d hd h
  by_cases hab : a = b
  · subst b
    exact Or.inl ⟨rfl, add_left_cancel h⟩
  have heq : a - b = d - c := sub_eq_sub_iff_add_eq_add.mpr (h.trans (add_comm b d))
  have hdc : d ≠ c := sub_ne_zero.mp (heq ▸ sub_ne_zero.mpr hab)
  have hp : (a, b) = (d, c) := hinj ⟨ha, hb, hab⟩ ⟨hd, hc, hdc⟩ heq
  exact Or.inr ⟨congrArg Prod.fst hp, (congrArg Prod.snd hp).symm⟩

end ErdosSwarm
