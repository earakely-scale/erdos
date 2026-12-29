import ErdosSwarm.Erdos530SidonThreeAP

/-!
# Sidon subgroups (Erdős Problem 530)

The Sidon condition allows repeated summands (see D. Park, Zenodo 10.5281/zenodo.24528338,
§1). In a subgroup we can compare `a + (-a)` with `0 + 0`, even when `a = -a`.
-/

namespace ErdosSwarm

/-- An additive subgroup is Sidon exactly when it is trivial. -/
theorem isSidon_addSubgroup_iff {G : Type*} [AddCommGroup G] (H : AddSubgroup G) :
    IsSidon (H : Set G) ↔ H = ⊥ := by
  rw [H.eq_bot_iff_forall]
  constructor
  · intro h a ha
    have hpair := h a ha 0 H.zero_mem (-a) (H.neg_mem ha) 0 H.zero_mem
      ((add_neg_cancel a).trans (add_zero 0).symm)
    exact hpair.elim And.left And.left
  · intro h a ha b hb c hc d hd _
    exact Or.inl ⟨(h a ha).trans (h b hb).symm, (h c hc).trans (h d hd).symm⟩

end ErdosSwarm
