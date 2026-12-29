import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Half of a hyperbola is a Sidon set (Erdős Problem 530)

Over any field, the points `(x, x⁻¹)` with `x` in a set that contains no two elements (equal or not)
of sum zero form a Sidon set. In a field with `q` elements, `q` odd, one element of each pair `±x`
gives `(q - 1) / 2` points in a group of order `q ^ 2`.
-/

namespace ErdosSwarm

/-- If no two elements of `s`, equal or not, have sum zero, then the points `(x, x⁻¹)` with `x ∈ s`
form a Sidon set. -/
theorem isSidon_graphOn_inv {F : Type*} [Field F] {s : Set F}
    (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ≠ 0) :
    IsSidon (s.graphOn fun x => x⁻¹) := by
  have h0 : ∀ a ∈ s, a ≠ 0 := fun a ha h => hs a ha a ha (by rw [h, add_zero])
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
  have h1 : a + c = b + d := congrArg Prod.fst h
  have h2 : a⁻¹ + c⁻¹ = b⁻¹ + d⁻¹ := congrArg Prod.snd h
  have ha0 := h0 a ha
  have hb0 := h0 b hb
  have hc0 := h0 c hc
  have hd0 := h0 d hd
  have h3 : (a + c) * (b * d) = (b + d) * (a * c) := by
    field_simp at h2
    linear_combination h2
  have h4 : a * c = b * d :=
    mul_left_cancel₀ (hs a ha c hc) (by linear_combination (a * c) * h1 - h3)
  have h5 : (a - b) * (a - d) = 0 := by linear_combination a * h1 - h4
  rcases mul_eq_zero.mp h5 with hab | had
  · obtain rfl := sub_eq_zero.mp hab
    exact Or.inl ⟨rfl, add_left_cancel h⟩
  · obtain rfl := sub_eq_zero.mp had
    exact Or.inr ⟨rfl, add_left_cancel (h.trans (add_comm _ _))⟩

end ErdosSwarm
