import ErdosSwarm

/-!
# The uniform eight-digit box and squared-norm level bounds from the root import

The examples check the endpoints for each cap and both exact margins.
The dimension, level and source monoid can vary with the cardinality.
The augmented-level examples allow arbitrary choices among tied maxima.
-/

namespace Erdos530BoxOccupancyCheck

open ErdosSwarm.Erdos530BoxOccupancy Filter

example : spanCoefficient 64 (7 / 6) = 3030 / 5551 ∧
    spanCoefficient 64 (9 / 7) = 25655 / 47097 ∧
    (25655 / 47097 - 49 / 90 : ℝ) = 133 / 470970 ∧ (49 / 90 : ℝ) < 25655 / 47097 := by
  norm_num [spanCoefficient]

example : spanCoefficient 16 (7 / 6) = 114 / 205 ∧
    spanCoefficient 16 (9 / 7) = 6671 / 12105 ∧
    (6671 / 12105 - 11 / 20 : ℝ) = 53 / 48420 ∧ (11 / 20 : ℝ) < 6671 / 12105 := by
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

example (α : ℕ → Type u) [∀ n, AddCommMonoid (α n)] (r : ℕ → ℕ) (t : ℕ → ℤ)
    (A : ∀ n, Finset (α n)) (hcard : ∀ n, (A n).card = n)
    (f : ∀ n, A n → Fin (r n) → ℤ) (hinj : ∀ n, Function.Injective (f n))
    (hdigit : ∀ n a i, 0 ≤ f n a i ∧ f n a i ≤ 7)
    (hsums : ∀ n, ErdosSwarm.Erdos530SymbolSpace.PreservesSums (A n) (f n))
    (hlevel : ∀ n a, ∑ i, f n a i ^ 2 = t n) :
    ∀ᶠ n : ℕ in atTop, ∃ S ⊆ A n, IsSidon (S : Set (α n)) ∧
      (6671 / 12105 : ℝ) * Real.sqrt n ≤ S.card := by
  obtain ⟨n₀, h₀⟩ := exists_threshold_sidon_subset_of_eight_digit_level.{u}
  exact eventually_atTop.mpr ⟨n₀, fun n hn =>
    h₀ n hn (A n) (hcard n) (f n) (hinj n) (hdigit n) (hsums n) (hlevel n)⟩

open ErdosSwarm.Erdos530DigitLevel

example {r t : ℕ} (hmax : ∀ s, (digitLevel r s).card ≤ (digitLevel r t).card) :
    ((augmentedDigitLevel r t).card : ℝ) / (digitLevel r t).card ∈
      Set.Icc 1 (1 + 2 * (49 * (r : ℝ) + 1) / 2 ^ r) :=
  card_ratio_augmentedDigitLevel_of_max hmax

example (t : ℕ → ℕ) (hmax : ∀ᶠ r : ℕ in atTop,
    ∀ s, (digitLevel r s).card ≤ (digitLevel r (t r)).card) :
    ∀ᶠ r : ℕ in atTop, ∃ S ⊆ digitLevel r (t r), IsSidon (S : Set ℕ) ∧
      (11 / 20 : ℝ) * Real.sqrt (augmentedDigitLevel r (t r)).card < S.card := by
  filter_upwards [eventually_exists_sidon_subset_of_max_digitLevel, hmax] with r hr ht
  exact hr (t r) ht

-- Two tied one-digit levels have different augmented cardinalities.
example : (∀ s, (digitLevel 1 s).card ≤ (digitLevel 1 4).card ∧
      (digitLevel 1 s).card ≤ (digitLevel 1 25).card) ∧
    (augmentedDigitLevel 1 4).card = 8 ∧ (augmentedDigitLevel 1 25).card = 9 := by
  obtain ⟨t, ht, hmax, _⟩ := exists_max_digitLevel 1
  have htable : ∀ j : Fin 50, (digitLevel 1 j).card ≤ 1 := by decide
  have hone := htable ⟨t, by omega⟩
  exact ⟨fun s => ⟨(hmax s).trans (hone.trans (by decide)), (hmax s).trans (hone.trans (by decide))⟩,
    by decide⟩

end Erdos530BoxOccupancyCheck
