import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Bose's Sidon set (Erdős Problem 530)

Let `K` be a field extension of `F` and let `θ` be an element of `K` outside `F`. The translates
`θ + a` with `a` in `F` form a Sidon set for the multiplication of `K`. If `F` has `q` elements and
`K` has degree 2 over `F`, these are `q` points of the cyclic group `Kˣ` of order `q ^ 2 - 1`. The
Sidon property itself does not use the degree.
-/

namespace ErdosSwarm

/-- The translates `θ + a`, `a ∈ F`, of an element `θ ∉ F` form a multiplicative Sidon set. -/
theorem isSidon_ofMul_image_range_add_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    {θ : K} (hθ : θ ∉ Set.range (algebraMap F K)) :
    IsSidon (Additive.ofMul '' Set.range fun a : F => θ + algebraMap F K a) := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ _ ⟨_, ⟨b, rfl⟩, rfl⟩ _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨_, ⟨d, rfl⟩, rfl⟩ h
  have hmul : (θ + algebraMap F K a) * (θ + algebraMap F K c) =
      (θ + algebraMap F K b) * (θ + algebraMap F K d) := congrArg Additive.toMul h
  have hlin : θ * algebraMap F K (a + c - b - d) = algebraMap F K (b * d - a * c) := by
    simp only [map_sub, map_add, map_mul]
    linear_combination hmul
  have hsum : a + c - b - d = 0 := by
    by_contra hne
    refine hθ ⟨(b * d - a * c) / (a + c - b - d), ?_⟩
    rw [map_div₀, ← hlin, mul_div_cancel_right₀ _ ((map_ne_zero (algebraMap F K)).mpr hne)]
  have hprod : b * d - a * c = 0 := by
    apply (algebraMap F K).injective
    rw [← hlin, hsum, map_zero, mul_zero]
  have hzero : (a - b) * (a - d) = 0 := by
    linear_combination a * hsum + hprod
  rcases mul_eq_zero.mp hzero with hab | had
  · obtain rfl := sub_eq_zero.mp hab
    obtain rfl : c = d := by linear_combination hsum
    exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl := sub_eq_zero.mp had
    obtain rfl : c = b := by linear_combination hsum
    exact Or.inr ⟨rfl, rfl⟩

end ErdosSwarm
