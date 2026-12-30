import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Unit pairs with sum one form a Sidon set (Erdős Problem 530)

In a field with `q` elements, the pairs of units `(u, 1 - u)` give `q - 2` points in a group of
order `(q - 1) ^ 2`. The product of two such points determines the product and the sum of their
first coordinates, hence the points themselves.
-/

namespace ErdosSwarm

/-- The pairs of units `(u, v)` of a field with `u + v = 1` form a Sidon set in the (additively
written) group `Fˣ × Fˣ`. -/
theorem isSidon_ofMul_image_units_add_eq_one (F : Type*) [Field F] :
    IsSidon (Additive.ofMul '' {p : Fˣ × Fˣ | (p.1 : F) + p.2 = 1}) := by
  have key : ∀ p q : Fˣ × Fˣ, (p.1 : F) + p.2 = 1 → (q.1 : F) + q.2 = 1 →
      (p.1 : F) = q.1 → p = q := fun p q hp hq h =>
    Prod.ext (Units.ext h) (Units.ext (by linear_combination hp - hq - h))
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
  rw [Set.mem_ofPred_eq] at ha hb hc hd
  have h1 : (a.1 : F) * c.1 = (b.1 : F) * d.1 :=
    congrArg (fun p : Additive (Fˣ × Fˣ) => (p.toMul.1 : F)) h
  have h2 : (a.2 : F) * c.2 = (b.2 : F) * d.2 :=
    congrArg (fun p : Additive (Fˣ × Fˣ) => (p.toMul.2 : F)) h
  have hadd : (a.1 : F) + c.1 = (b.1 : F) + d.1 := by
    linear_combination h1 - h2 + (c.2 : F) * ha + (1 - (a.1 : F)) * hc
      - (d.2 : F) * hb - (1 - (b.1 : F)) * hd
  have hzero : ((a.1 : F) - b.1) * ((a.1 : F) - d.1) = 0 := by
    linear_combination (a.1 : F) * hadd - h1
  rcases mul_eq_zero.mp hzero with hab | had
  · obtain rfl := key a b ha hb (sub_eq_zero.mp hab)
    exact Or.inl ⟨rfl, add_left_cancel h⟩
  · obtain rfl := key a d ha hd (sub_eq_zero.mp had)
    exact Or.inr ⟨rfl, add_left_cancel (h.trans (add_comm _ _))⟩

end ErdosSwarm
