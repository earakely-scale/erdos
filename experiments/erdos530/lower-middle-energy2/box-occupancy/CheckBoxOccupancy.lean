import ErdosSwarm

/-!
# The uniform eight-digit box bound from the root import

The examples check both endpoints, the exact gain over `49/90`, and a family
with a different source monoid, dimension and box model at each cardinality.
-/

namespace Erdos530BoxOccupancyCheck

open ErdosSwarm.Erdos530BoxOccupancy Filter

example : spanCoefficient 64 (7 / 6) = 3030 / 5551 ∧
    spanCoefficient 64 (9 / 7) = 25655 / 47097 ∧
    (25655 / 47097 - 49 / 90 : ℝ) = 133 / 470970 ∧ (49 / 90 : ℝ) < 25655 / 47097 := by
  norm_num [spanCoefficient]

example (x : ℝ) (hlo : 7 / 6 ≤ x) (hhi : x ≤ 9 / 7) :
    25655 / 47097 ≤ (64 * x ^ 2 - 31) / (x * (64 * x ^ 2 + 1)) := by
  convert le_spanCoefficient_64 hlo hhi using 1
  unfold spanCoefficient
  ring

universe u

example (α : ℕ → Type u) [∀ n, AddCommMonoid (α n)] (r : ℕ → ℕ)
    (A : ∀ n, Finset (α n)) (hcard : ∀ n, (A n).card = n)
    (f : ∀ n, A n → Fin (r n) → ℤ) (hinj : ∀ n, Function.Injective (f n))
    (hdigit : ∀ n a i, 0 ≤ f n a i ∧ f n a i ≤ 7)
    (hsums : ∀ n (a b c d : A n), (a : α n) + b = (c : α n) + d →
      f n a + f n b = f n c + f n d) :
    ∀ᶠ n : ℕ in atTop, ∃ S ⊆ A n, IsSidon (S : Set (α n)) ∧
      (25655 / 47097 : ℝ) * Real.sqrt n ≤ S.card := by
  obtain ⟨n₀, h₀⟩ := exists_threshold_sidon_subset_of_eight_digit_box.{u}
  exact eventually_atTop.mpr ⟨n₀, fun n hn =>
    h₀ n hn (A n) (hcard n) (f n) (hinj n) (hdigit n) (hsums n)⟩

end Erdos530BoxOccupancyCheck
