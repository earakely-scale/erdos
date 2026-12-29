import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# A greedy bound for maximal Sidon subsets (Erdős Problem 530)

The greedy count recalled by Phal and Gemini in §1 gives a cube-root lower bound.
In an abelian group with injective doubling, the points that cannot be added to
a Sidon set `A` are covered by the solutions of `x + x ∈ A + A` and by `A + A - A`.
-/

namespace ErdosSwarm

open Finset
open scoped Pointwise

/-- If no point of `B` outside `A` extends the Sidon set `A`, then its size bounds that of `B`. -/
theorem card_le_of_maximal_isSidon {G : Type*} [AddCommGroup G]
    (h2 : Function.Injective fun x : G => x + x) {A B : Finset G} (hA : IsSidon (A : Set G))
    (hmax : ∀ x ∈ B, x ∉ A → ¬ IsSidon ((A : Set G) ∪ {x})) :
    B.card ≤ A.card + A.card ^ 2 + A.card ^ 3 := by
  classical
  let D := B.filter fun x => x + x ∈ A + A
  have hD : D.card ≤ (A + A).card :=
    card_le_card_of_injOn (fun x => x + x) (fun _ hx => (mem_filter.mp hx).2) h2.injOn
  have hcover : B ⊆ A ∪ D ∪ (A + A - A) := by
    intro x hx
    simp only [mem_union]
    by_contra hout
    apply hmax x hx (fun ha => hout (.inl (.inl ha)))
    refine (Set.IsSidon.insert hA).2 (.inr fun a ha b hb => ⟨?_, fun c hc => ?_⟩)
    · intro he
      exact hout (.inl (.inr (mem_filter.mpr ⟨hx, he.symm ▸ add_mem_add ha hb⟩)))
    · intro he
      exact hout (.inr ((eq_sub_of_add_eq he).symm ▸ sub_mem_sub (add_mem_add hb hc) ha))
  have hsum : (A + A).card ≤ A.card ^ 2 := by rw [sq]; exact card_add_le
  calc
    B.card ≤ (A ∪ D ∪ (A + A - A)).card := card_le_card hcover
    _ ≤ A.card + D.card + (A + A - A).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ A.card + A.card ^ 2 + A.card ^ 3 := by
      rw [pow_succ _ 2]
      exact Nat.add_le_add (Nat.add_le_add_left (hD.trans hsum) _)
        (card_sub_le.trans (Nat.mul_le_mul_right _ hsum))

end ErdosSwarm
