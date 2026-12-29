import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Sumsets contained in Sidon sets (Erdős Problem 530)

The Sidon condition tests repeated summands too (D. Park, §1, Zenodo 24528338).
If a Sidon set contains `{a, a'} + {b, b'}`, the two diagonals have equal sums,
forcing `a = a'` or `b = b'`. Conversely, `x + y = z + w` gives the sumset
`{0, w - x} + {x, z} = {x, z, w, y}`.
-/

namespace ErdosSwarm

open scoped Pointwise

theorem isSidon_iff_forall_add_subset {G : Type*} [AddCommGroup G] {S : Set G} :
    IsSidon S ↔ ∀ A B : Set G, A + B ⊆ S → A.Subsingleton ∨ B.Subsingleton := by
  constructor
  · intro hS A B h
    refine or_iff_not_imp_left.mpr fun hA => ?_
    obtain ⟨a, ha, a', ha', hne⟩ := Set.not_subsingleton_iff.mp hA
    intro b hb b' hb'
    rcases hS _ (h (Set.add_mem_add ha hb)) _ (h (Set.add_mem_add ha hb'))
        _ (h (Set.add_mem_add ha' hb')) _ (h (Set.add_mem_add ha' hb)) (by ac_rfl) with
      ⟨heq, _⟩ | ⟨heq, _⟩
    · exact add_left_cancel heq
    · exact (hne (add_right_cancel heq)).elim
  · intro h x hx z hz y hy w hw heq
    have hsub : ({0, w - x} : Set G) + {x, z} ⊆ S := by
      intro u hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.mp hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simpa using hx
      · simpa using hz
      · simpa using hw
      · rwa [add_comm, ← add_sub_assoc, ← heq, add_comm x y, add_sub_cancel_right]
    rcases h _ _ hsub with hA | hB
    · have hxw : x = w := (sub_eq_zero.mp (hA (by simp) (by simp) : w - x = 0)).symm
      subst w
      exact Or.inr ⟨rfl, add_left_cancel (heq.trans (add_comm z x))⟩
    · have hxz : x = z := hB (by simp) (by simp)
      subst z
      exact Or.inl ⟨rfl, add_left_cancel heq⟩

end ErdosSwarm
