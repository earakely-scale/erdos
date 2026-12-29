import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Sum graphs of Sidon sets (Erdős Problem 530)

Join `u` and `w` when `u + w ∈ A`, allowing loops. A common neighbour of `u` and `v`
gives a representation of `u - v` as a difference of elements of `A`.
-/

namespace ErdosSwarm

/-- A set is Sidon exactly when distinct vertices in its sum graph have at most one
common neighbour. -/
theorem isSidon_iff_subsingleton_common_add_mem {G : Type*} [AddCommGroup G] {A : Set G} :
    IsSidon A ↔ ∀ u v : G, u ≠ v → {w | u + w ∈ A ∧ v + w ∈ A}.Subsingleton := by
  constructor
  · intro hA u v huv w hw w' hw'
    rcases hA _ hw.1 _ hw.2 _ hw'.2 _ hw'.1 (by ac_rfl) with h | h
    · exact (huv (add_right_cancel h.1)).elim
    · exact add_left_cancel h.1
  · intro h a ha b hb c hc d hd heq
    by_cases hab : a = b
    · subst b
      exact Or.inl ⟨rfl, add_left_cancel heq⟩
    have hcd : b - a + d = c := by
      rw [sub_add_eq_add_sub, ← heq, add_comm a c, add_sub_cancel_right]
    have had : a = d := h 0 (b - a) (sub_ne_zero.mpr (Ne.symm hab)).symm
      ⟨by rwa [zero_add], by rwa [sub_add_cancel]⟩ ⟨by rwa [zero_add], by rwa [hcd]⟩
    subst d
    exact Or.inr ⟨rfl, add_left_cancel (heq.trans (add_comm b a))⟩

end ErdosSwarm
