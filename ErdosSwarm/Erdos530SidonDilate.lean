import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Integer dilations of Sidon sets (Erdős Problem 530)

Cancelling a common nonzero factor reduces equality of pair sums in the image
to equality of pair sums in the original set.
-/

namespace ErdosSwarm

/-- Multiplication by a nonzero integer preserves the Sidon property. -/
theorem isSidon_image_mul_left {A : Set ℤ} (hA : IsSidon A) {c : ℤ} (hc : c ≠ 0) :
    IsSidon ((c * ·) '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  rw [← mul_add, ← mul_add] at h
  rcases hA a ha b hb x hx y hy (mul_left_cancel₀ hc h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end ErdosSwarm
