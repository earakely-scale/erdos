import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Basic

/-!
# A symmetric Sidon set has at most two elements (Erdős Problem 530)

If a Sidon set is closed under the reflection `x ↦ c - x`, then it is `{a, c - a}` for each of its
elements `a`, because every pair `x, c - x` has the same sum `c`. The case `c = 0` covers sets with
`A = -A`.
-/

namespace ErdosSwarm

/-- A Sidon set that is closed under `x ↦ c - x` is `{a, c - a}` for each of its elements `a`. -/
theorem eq_pair_of_isSidon_of_sub_mem {G : Type*} [AddCommGroup G] {A : Set G} {c : G}
    (hA : IsSidon A) (hc : ∀ x ∈ A, c - x ∈ A) {a : G} (ha : a ∈ A) :
    A = {a, c - a} := by
  refine Set.Subset.antisymm (fun b hb => ?_) ?_
  · have h : a + (c - a) = b + (c - b) := by rw [add_sub_cancel, add_sub_cancel]
    rcases hA a ha b hb (c - a) (hc a ha) (c - b) (hc b hb) h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1.symm
    · exact Or.inr h2.symm
  · rintro b (rfl | rfl)
    exacts [ha, hc a ha]

end ErdosSwarm
