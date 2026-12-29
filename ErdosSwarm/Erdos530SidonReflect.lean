import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Reflecting Sidon sets in a natural number interval (Erdős problem 530)

For `a, b ≤ M`, the reflected pair has sum `2 * M - (a + b)`. The bounds
ensure that subtraction in `ℕ` preserves the information in the original sum.
-/

namespace ErdosSwarm

/-- Reflection in the interval `[0, M]` preserves the Sidon property. -/
theorem isSidon_image_sub_left {A : Set ℕ} {M : ℕ} (hA : IsSidon A) (hM : ∀ a ∈ A, a ≤ M) :
    IsSidon ((M - ·) '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
  have hsum : a + x = b + y := by
    have := hM a ha
    have := hM b hb
    have := hM x hx
    have := hM y hy
    dsimp only at h
    omega
  rcases hA a ha b hb x hx y hy hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

end ErdosSwarm
