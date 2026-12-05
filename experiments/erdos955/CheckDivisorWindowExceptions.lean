import ErdosSwarm

/-! Root-import checks for the distinct exceptional inputs in the divisor window. -/

namespace CheckDivisorWindowExceptions

open Finset ErdosSwarm.Erdos955

open scoped Classical in
example : ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ (X : ℕ) (y z S M A B : ℝ),
    y₀ ≤ y → y ≤ z → z ≤ X → 1 < S → 1 < M → M ≤ A → A ≤ B →
    let D := Real.log (Real.log X) - Real.log (Real.log y)
    let W := (Ioc 0 X).filter fun n => ∃ d : ℕ, d ∣ n ∧ ⌊A⌋₊ < d ∧ d ≤ ⌊B⌋₊
    let G := goodDivisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ ⌊y⌋₊ ⌊z⌋₊ ⌊S⌋₊ ⌊M⌋₊ ⌊(17 / 12 : ℝ) * D⌋₊
    ((W \ G).card : ℝ) ≤ M * B + 4 * X * Real.log z / Real.log M +
      4 * X * Real.log y / Real.log S + X / (⌊y⌋₊ : ℝ) +
      X * Real.exp ((7 / 500) / Real.log X - D / 37875) := by
  obtain ⟨y₀, h₀, h⟩ := exists_card_divisorWindowInputs_sdiff_good_le
  refine ⟨y₀, h₀, ?_⟩
  intro X y z S M A B hy hyz hzX hS hM hMA hAB D W G
  have hw : W = divisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ := by
    ext n
    simp only [W, mem_filter, mem_divisorWindowInputs, mem_Ioc]
  rw [hw]
  exact h X y z S M A B hy hyz hzX hS hM hMA hAB

example {X Y n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hn : 0 < n) (hnX : n ≤ X) :
    ⌊H⌋₊ < largePrimeCount Y n ↔ H < (markedPrimeCount ((Ioc Y X).filter Nat.Prime) n : ℝ) :=
  floor_lt_largePrimeCount_iff hH (mem_Ioc.mpr ⟨hn, hnX⟩)

private theorem window_log_difference :
    Real.log (Real.log 125) - Real.log (Real.log (Real.sqrt 5)) = Real.log 6 := by
  have hl : 0 < Real.log 5 := Real.log_pos (by norm_num)
  rw [show (125 : ℝ) = 5 ^ 3 by norm_num, Real.log_pow, Real.log_sqrt (by norm_num),
    ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

private theorem window_cap :
    ⌊(17 / 12 : ℝ) * (Real.log (Real.log 125) - Real.log (Real.log (Real.sqrt 5)))⌋₊ = 2 := by
  rw [window_log_difference, Nat.floor_eq_iff' (by decide : 2 ≠ 0),
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  norm_num only [Nat.cast_ofNat]
  constructor
  · linarith only [Real.log_two_gt_d9, Real.log_three_gt_d9]
  · linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]

-- Compute the sets at these cutoffs independently of the eventual prime threshold.
example :
    let D := Real.log (Real.log 125) - Real.log (Real.log (Real.sqrt 5))
    let W := divisorWindowInputs 125 ⌊(11 / 2 : ℝ)⌋₊ ⌊(15 / 2 : ℝ)⌋₊
    let G := goodDivisorWindowInputs 125 ⌊(11 / 2 : ℝ)⌋₊ ⌊(15 / 2 : ℝ)⌋₊ ⌊Real.sqrt 5⌋₊
      ⌊(5 / 2 : ℝ)⌋₊ ⌊(3 / 2 : ℝ)⌋₊ ⌊(3 / 2 : ℝ)⌋₊ ⌊(17 / 12 : ℝ) * D⌋₊
    W.card = 35 ∧ G = {21, 35, 77, 91, 119} ∧ (W \ G).card = 30 := by
  dsimp only
  rw [window_cap, show ⌊Real.sqrt 5⌋₊ = 2 from
    (Real.nat_floor_real_sqrt_eq_nat_sqrt (a := 5)).trans (by decide +kernel)]
  rw [show ⌊(11 / 2 : ℝ)⌋₊ = 5 by norm_num, show ⌊(15 / 2 : ℝ)⌋₊ = 7 by norm_num,
    show ⌊(5 / 2 : ℝ)⌋₊ = 2 by norm_num, show ⌊(3 / 2 : ℝ)⌋₊ = 1 by norm_num]
  decide +kernel

-- Both 6 and 7 witness 42. The square of 7 excludes 49, and 105 has three large primes.
example :
    let W := divisorWindowInputs 125 5 7
    let G := goodDivisorWindowInputs 125 5 7 2 2 1 1 2
    (Nat.divisors 42).filter (· ∈ Ioc 5 7) = {6, 7} ∧ 42 ∈ W \ G ∧
      49 ∈ W \ G ∧ 7 ^ 2 ∣ (49 : ℕ) ∧ 49 ∈ largePrimeSquareInputs 125 2 ∧
      105 ∈ W \ G ∧ largePrimeCount 2 105 = 3 := by decide +kernel

#print axioms largePrimeCount_eq_markedPrimeCount
#print axioms floor_lt_largePrimeCount_iff
#print axioms exists_card_divisorWindowInputs_sdiff_good_le

end CheckDivisorWindowExceptions
