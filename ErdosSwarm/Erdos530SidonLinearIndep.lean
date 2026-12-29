import ErdosSwarm.Erdos530SidonThreeAP
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linearly independent sets and Sidon sets (Erdős Problem 530)

A linearly independent set in a vector space over a field in which `2 ≠ 0` is Sidon. The
assumption on `2` is needed: in characteristic 2, `a + a = c + c` for all `a` and `c`.
-/

namespace ErdosSwarm

/-- A linearly independent set over a field with `2 ≠ 0` is Sidon. -/
theorem isSidon_of_linearIndepOn {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (h2 : (2 : F) ≠ 0) {A : Set V} (hA : LinearIndepOn F id A) : IsSidon A := by
  classical
  intro a ha c hc b hb d hd h
  by_cases hca : c = a
  · subst hca
    exact Or.inl ⟨rfl, add_left_cancel h⟩
  by_cases hda : d = a
  · subst hda
    exact Or.inr ⟨rfl, add_left_cancel (h.trans (add_comm c d))⟩
  exfalso
  have hinj : Function.Injective (Finsupp.linearCombination F fun x : A => id (x : V)) := hA
  have hs : (Finsupp.single (⟨a, ha⟩ : A) (1 : F) + Finsupp.single ⟨b, hb⟩ 1) =
      Finsupp.single ⟨c, hc⟩ 1 + Finsupp.single ⟨d, hd⟩ 1 := hinj (by simpa using h)
  -- Compare the coefficients of `a`: `1` or `2` on the left, `0` on the right.
  have he := DFunLike.congr_fun hs ⟨a, ha⟩
  by_cases hba : b = a
  · subst hba
    simp [hca, hda, one_add_one_eq_two, h2] at he
  · simp [hca, hda, hba] at he

end ErdosSwarm
