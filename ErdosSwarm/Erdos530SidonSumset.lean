import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sym

/-!
# Sumsets of finite Sidon sets (Erdős Problem 530)

The sum map on unordered pairs, including pairs with equal entries, has image
`A + A`. The Sidon condition says exactly that this map is injective on `A.sym2`.
-/

namespace ErdosSwarm

open Finset
open scoped Pointwise

/-- A finite set is Sidon if and only if each unordered pair gives a distinct sum. -/
theorem isSidon_iff_card_add_self {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (A : Finset M) :
    IsSidon (A : Set M) ↔ (A + A).card = (A.card + 1).choose 2 := by
  let pairSum : Sym2 M → M := Sym2.lift ⟨(· + ·), add_comm⟩
  have himage : A.sym2.image pairSum = A + A := by
    rw [sym2_eq_image, image_image]
    exact image_add_product
  rw [← himage, ← card_sym2, card_image_iff]
  constructor
  · rintro h ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp hab
    obtain ⟨hc, hd⟩ := mk_mem_sym2_iff.mp hcd
    exact Sym2.eq_iff.mpr (h a ha c hc b hb d hd heq)
  · intro h a ha c hc b hb d hd heq
    exact Sym2.eq_iff.mp (h (mk_mem_sym2_iff.mpr ⟨ha, hb⟩) (mk_mem_sym2_iff.mpr ⟨hc, hd⟩) heq)

end ErdosSwarm
