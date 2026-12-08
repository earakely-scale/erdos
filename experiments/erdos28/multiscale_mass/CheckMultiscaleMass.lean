import ErdosSwarm

/-! # Four-adic prefix counts and repeated positive differences -/

open ErdosSwarm.Erdos28 Finset
open ErdosSwarm.Erdos530Gap (differenceStarts)

example (A : Set ℕ) {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) (hA : (S : Set ℕ) ⊆ A) :
    4 * (∑ d ∈ Ico 1 N, (differenceStarts S d).card.choose 2) ≤
      4 * S.card + fourfoldSquareMass A (2 * N) :=
  four_mul_sum_choose_differenceStarts_le A hS hA

example (A : Set ℕ) (L m : ℕ) :
    ∑ j ∈ range (m + 1), (prefixCount A (4 ^ j * L) : ℝ) ^ 2 / (4 : ℝ) ^ j ≤
      12 * (prefixCount A (4 ^ m * L) : ℝ) + 8 * ((L - 1 : ℕ) : ℝ) +
        2 * (fourfoldSquareMass A (2 * (4 ^ m * L)) : ℝ) :=
  sum_sq_prefixCount_four_adic_le_fourfoldSquareMass A L m

example (A : Set ℕ) (m : ℕ) :
    (∑ j ∈ range (m + 1), (prefixCount A (4 ^ j * 0) : ℝ) ^ 2 / (4 : ℝ) ^ j) = 0 ∧
      fourfoldSquareMass A (2 * (4 ^ m * 0)) = 0 := by
  simp [fourfoldSquareMass]

example (A : Set ℕ) (L : ℕ) :
    (prefixCount A L : ℝ) ^ 2 ≤ 12 * (prefixCount A L : ℝ) +
      8 * ((L - 1 : ℕ) : ℝ) + 2 * (fourfoldSquareMass A (2 * L) : ℝ) := by
  simpa using sum_sq_prefixCount_four_adic_le_fourfoldSquareMass A L 0

private theorem prefix_coe (S : Finset ℕ) (n : ℕ) :
    prefixCount (S : Set ℕ) n = (S ∩ range n).card := by
  rw [prefixCount, ← Set.ncard_coe_finset]
  congr 1
  ext
  simp

-- The strict prefixes [0,1) and [0,4) contain one and three points.
example : (∑ j ∈ range 2, (prefixCount (range 3 : Set ℕ) (4 ^ j) : ℝ) ^ 2 /
    (4 : ℝ) ^ j) = 13 / 4 := by
  have h₁ : prefixCount (range 3 : Set ℕ) 1 = 1 := by rw [prefix_coe]; decide
  have h₄ : prefixCount (range 3 : Set ℕ) 4 = 3 := by rw [prefix_coe]; decide
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, h₁, h₄]
  norm_num

-- The triple has one repeated difference, charged to the diagonal at 2.
-- The four-point interval has four comparisons and square mass 16 at the sum 3.
example :
    (∑ d ∈ Ico 1 3, (differenceStarts (range 3) d).card.choose 2) = 1 ∧
    fourfoldSquareMass (range 3 : Set ℕ) 6 = 0 ∧
    (∑ d ∈ Ico 1 4, (differenceStarts (range 4) d).card.choose 2) = 4 ∧
    fourfoldSquareMass (range 4 : Set ℕ) 8 = 16 := by
  unfold fourfoldSquareMass
  simp_rw [sumRep_eq_twice_strictSumCount]
  decide

#print axioms ErdosSwarm.Erdos39.sum_sq_four_adic_counts_le_differenceStarts
#print axioms four_mul_sum_choose_differenceStarts_le
#print axioms sum_sq_prefixCount_four_adic_le_fourfoldSquareMass
