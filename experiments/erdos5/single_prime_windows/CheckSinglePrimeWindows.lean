import ErdosSwarm

/-! First-order counts for exactly-one and nonempty logarithmic prime windows. -/

open Filter Finset Real
open ErdosSwarm.Erdos5

example : ∃ K > (0 : ℝ), ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    |(((range X).filter fun x => ((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card = 1).card : ℝ) /
        ((Nat.primeCounting X : ℝ) * log X) - c| ≤ K * c ^ 2 ∧
    |(((range X).filter fun x => 1 ≤ ((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card).card : ℝ) /
        ((Nat.primeCounting X : ℝ) * log X) - c| ≤ K * c ^ 2 :=
  exists_logWindowCount_quadratic_error

example : ∃ a > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo (0 : ℝ) c₀,
    a * c ≤ {x : ℕ | ((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card = 1}.lowerDensity
      Set.univ :=
  exists_singlePrimeWindow_lowerDensity

example (X : ℕ) : singlePrimeWindowCount 0 X = 0 ∧ nonemptyLogWindowCount 0 X = 0 := by
  simp [singlePrimeWindowCount, nonemptyLogWindowCount, primesInWindow]

-- Of the starts below 3, only x = 2 contributes. For c = 1/log 2 its window
-- is (2,3], which contains the right endpoint and excludes the prime at the start.
example : (singlePrimeWindowCount (1 / log 2) 3, nonemptyLogWindowCount (1 / log 2) 3) =
    (1, 1) := by
  have h : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [singlePrimeWindowCount, nonemptyLogWindowCount, card_filter, card_filter]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [h, div_mul_cancel₀]
  decide

-- The same start now has window (2,5], containing both 3 and 5.
example : (singlePrimeWindowCount (3 / log 2) 3, nonemptyLogWindowCount (3 / log 2) 3) =
    (0, 1) := by
  have h : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [singlePrimeWindowCount, nonemptyLogWindowCount, card_filter, card_filter]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [h, div_mul_cancel₀]
  decide

#print axioms ErdosSwarm.Erdos5.exists_logWindowCount_quadratic_error
#print axioms ErdosSwarm.Erdos5.exists_singlePrimeWindow_lowerDensity
