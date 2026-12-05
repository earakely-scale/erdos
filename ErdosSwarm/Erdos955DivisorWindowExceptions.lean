import ErdosSwarm.Erdos955DivisorTuples
import ErdosSwarm.Erdos955MarkedPrimes
import ErdosSwarm.Erdos955PrimeIntervals

/-!
# Exceptional inputs in the divisor window for Erdős problem 955

The conditions in (5) of `experiments/erdos955/divisor-window/NOTES.md` discard
whole inputs before a divisor is marked. We bound the number discarded at finite
`X`, with real cutoffs and the strict prime-count tail at `(17/12) D`, where
`D = log (log X) - log (log y)`.
-/

namespace ErdosSwarm.Erdos955

open Finset

/-- Positive inputs up to `X` with at least one divisor in the half-open window `(A,B]`. -/
def divisorWindowInputs (X A B : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => ∃ d ∈ n.divisors, d ∈ Ioc A B

theorem mem_divisorWindowInputs {X A B n : ℕ} :
    n ∈ divisorWindowInputs X A B ↔ n ∈ Ioc 0 X ∧ ∃ d : ℕ, d ∣ n ∧ d ∈ Ioc A B := by
  rw [divisorWindowInputs, mem_filter]
  refine and_congr_right fun hn => ?_
  simp [Nat.mem_divisors, (mem_Ioc.mp hn).1.ne']

/-- Every prime dividing a positive `n ≤ X` is at most `X`, so the large-prime
count agrees with the marked-prime count on this one fixed interval. -/
theorem largePrimeCount_eq_markedPrimeCount {X Y n : ℕ} (hn : n ∈ Ioc 0 X) :
    largePrimeCount Y n = markedPrimeCount ((Ioc Y X).filter Nat.Prime) n := by
  apply congrArg Finset.card
  ext p
  obtain ⟨hn₀, hnX⟩ := mem_Ioc.mp hn
  simp only [largePrimeFactors, mem_filter, Nat.mem_primeFactors, mem_Ioc]
  exact ⟨fun ⟨⟨hp, hd, _⟩, hY⟩ => ⟨⟨⟨hY, (Nat.le_of_dvd hn₀ hd).trans hnX⟩, hp⟩, hd⟩,
    fun ⟨⟨⟨hY, _⟩, hp⟩, hd⟩ => ⟨⟨hp, hd, hn₀.ne'⟩, hY⟩⟩

theorem floor_lt_largePrimeCount_iff {X Y n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hn : n ∈ Ioc 0 X) :
    ⌊H⌋₊ < largePrimeCount Y n ↔
      H < (markedPrimeCount ((Ioc Y X).filter Nat.Prime) n : ℝ) := by
  rw [Nat.floor_lt hH, largePrimeCount_eq_markedPrimeCount hn]

/-- Cover the discarded inputs by the five ways a member of the window can fail
the conditions defining `goodDivisorWindowInputs`. -/
private theorem card_excluded_le_sum (X A B Y Z S M k : ℕ) :
    (divisorWindowInputs X A B \ goodDivisorWindowInputs X A B Y Z S M k).card ≤
      M * B + ((Ioc 0 X).filter fun n => M < smallPrimePart Z n).card +
        ((Ioc 0 X).filter fun n => S < smallPrimePart Y n).card +
        (largePrimeSquareInputs X Y).card +
        ((Ioc 0 X).filter fun n => k < largePrimeCount Y n).card := by
  let small := Ioc 0 (M * B)
  let zPart := (Ioc 0 X).filter fun n => M < smallPrimePart Z n
  let yPart := (Ioc 0 X).filter fun n => S < smallPrimePart Y n
  let tail := (Ioc 0 X).filter fun n => k < largePrimeCount Y n
  have hcover : divisorWindowInputs X A B \ goodDivisorWindowInputs X A B Y Z S M k ⊆
      small ∪ zPart ∪ yPart ∪ largePrimeSquareInputs X Y ∪ tail := by
    intro n hn
    obtain ⟨hnW, hnG⟩ := mem_sdiff.mp hn
    obtain ⟨hnX, hd⟩ := mem_divisorWindowInputs.mp hnW
    by_contra h
    simp only [mem_union, not_or] at h
    obtain ⟨⟨⟨⟨hs, hZ⟩, hY⟩, hsq⟩, hk⟩ := h
    apply hnG
    refine mem_goodDivisorWindowInputs.mpr ⟨hnX, ?_, ?_, ?_, ?_, ?_, hd⟩
    · exact lt_of_not_ge fun h => hs (mem_Ioc.mpr ⟨(mem_Ioc.mp hnX).1, h⟩)
    · exact le_of_not_gt fun h => hZ (mem_filter.mpr ⟨hnX, h⟩)
    · exact le_of_not_gt fun h => hY (mem_filter.mpr ⟨hnX, h⟩)
    · exact le_of_not_gt fun h => hk (mem_filter.mpr ⟨hnX, h⟩)
    · intro p hp hYp h₂
      exact hsq (mem_largePrimeSquareInputs.mpr ⟨hnX, p, hp, hYp, h₂⟩)
  apply (card_le_card hcover).trans
  grw [card_union_le, card_union_le, card_union_le, card_union_le]
  simp [small, zPart, yPart, tail]

open scoped Classical in
private theorem card_smallPrimePart_floor_gt_le (X : ℕ) {z M : ℝ} (hz : 1 ≤ z) (hM : 1 < M) :
    (((Ioc 0 X).filter fun n => ⌊M⌋₊ < smallPrimePart ⌊z⌋₊ n).card : ℝ) ≤
      4 * X * Real.log z / Real.log M := by
  have hz₀ := Nat.floor_pos.mpr hz
  have hM₀ := zero_lt_one.trans hM
  calc
    _ ≤ (((Ioc 0 X).filter fun n => Real.log M < Real.log (smallPrimePart ⌊z⌋₊ n)).card : ℝ) := by
      apply Nat.cast_le.mpr (card_le_card ?_)
      intro n hn
      obtain ⟨hnX, hpart⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnX, Real.log_lt_log hM₀ ((Nat.floor_lt hM₀.le).mp hpart)⟩
    _ ≤ _ := card_filter_log_smallPrimePart_gt_le X hz₀ (Real.log_pos hM)
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos hM).le
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hz₀)
        (Nat.floor_le (zero_le_one.trans hz))) (by positivity)

open scoped Classical in
private theorem card_largePrimeCount_tail_le {X Y : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hrec : (∑ p ∈ (Ioc Y X).filter Nat.Prime, (p : ℝ)⁻¹) ≤
      (7 / 5) * (D + 1 / Real.log X)) :
    (((Ioc 0 X).filter fun n => ⌊(17 / 12 : ℝ) * D⌋₊ < largePrimeCount Y n).card : ℝ) ≤
      X * Real.exp ((7 / 500) / Real.log X - D / 37875) := by
  let P := (Ioc Y X).filter Nat.Prime
  have heq : ((Ioc 0 X).filter fun n => ⌊(17 / 12 : ℝ) * D⌋₊ < largePrimeCount Y n) =
      (Ioc 0 X).filter fun n => (17 / 12 : ℝ) * D < (markedPrimeCount P n : ℝ) :=
    filter_congr fun n hn => floor_lt_largePrimeCount_iff (mul_nonneg (by norm_num) hD) hn
  rw [heq]
  apply (card_markedPrimeCount_gt_le P (fun p hp => (mem_filter.mp hp).2) X
    (z := 101 / 100) (by norm_num) _).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg X)
  dsimp only [P]
  calc
    _ ≤ (101 / 100 - 1) * ((7 / 5) * (D + 1 / Real.log X)) -
        (17 / 12) * D * Real.log (101 / 100) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hrec (by norm_num)) _
    _ = (7 / 500) / Real.log X -
        ((17 / 12) * Real.log (101 / 100) - (7 / 5) * (101 / 100 - 1)) * D := by ring
    _ ≤ _ := by
      rw [show D / 37875 = (1 / 37875) * D by ring]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right primeDivisorCount_log_saving hD) _

/-- One absolute lower cutoff suffices for all five finite errors. Each member
of the set difference counts once, regardless of how many divisors witness it. -/
theorem exists_card_divisorWindowInputs_sdiff_good_le :
    ∃ y₀ : ℝ, 1 < y₀ ∧ ∀ (X : ℕ) (y z S M A B : ℝ),
      y₀ ≤ y → y ≤ z → z ≤ X → 1 < S → 1 < M → M ≤ A → A ≤ B →
      let D := Real.log (Real.log X) - Real.log (Real.log y)
      let k := ⌊(17 / 12 : ℝ) * D⌋₊
      ((divisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ \
        goodDivisorWindowInputs X ⌊A⌋₊ ⌊B⌋₊ ⌊y⌋₊ ⌊z⌋₊ ⌊S⌋₊ ⌊M⌋₊ k).card : ℝ) ≤
        M * B + 4 * X * Real.log z / Real.log M + 4 * X * Real.log y / Real.log S +
        X / (⌊y⌋₊ : ℝ) + X * Real.exp ((7 / 500) / Real.log X - D / 37875) := by
  obtain ⟨y₀, h₀, _, hrec⟩ := exists_primeReciprocal_interval_bounds
  refine ⟨y₀, h₀, ?_⟩
  intro X y z S M A B hy hyz hzX hS hM hMA hAB D k
  have hy₁ := h₀.trans_le hy
  have hyX := hyz.trans hzX
  have hD : 0 ≤ D := sub_nonneg.mpr (Real.log_le_log (Real.log_pos hy₁)
    (Real.log_le_log (zero_lt_one.trans hy₁) hyX))
  have hsum := (hrec y X hy hyX).1
  rw [Nat.floor_natCast] at hsum
  have htail := card_largePrimeCount_tail_le hD hsum
  have hsq := card_largePrimeSquareInputs_le (Nat.floor_pos.mpr hy₁.le)
    (show ⌊y⌋₊ ≤ X by simpa using Nat.floor_mono hyX)
  have hM₀ := zero_le_one.trans hM.le
  have hsmall : (↑(⌊M⌋₊ * ⌊B⌋₊) : ℝ) ≤ M * B := by
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.floor_le hM₀) (Nat.floor_le ((hM₀.trans hMA).trans hAB))
      (Nat.cast_nonneg _) hM₀
  have hcard := (Nat.cast_le (α := ℝ)).mpr
    (card_excluded_le_sum X ⌊A⌋₊ ⌊B⌋₊ ⌊y⌋₊ ⌊z⌋₊ ⌊S⌋₊ ⌊M⌋₊ k)
  simp only [Nat.cast_add] at hcard
  exact hcard.trans (add_le_add (add_le_add (add_le_add (add_le_add hsmall
    (card_smallPrimePart_floor_gt_le X (hy₁.le.trans hyz) hM))
    (card_smallPrimePart_floor_gt_le X hy₁.le hS)) hsq) htail)

end ErdosSwarm.Erdos955
