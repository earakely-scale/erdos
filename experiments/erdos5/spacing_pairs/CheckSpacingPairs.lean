import ErdosSwarm

/-! Check the all-orders spacing counts and their logarithmic bound through the root import. -/

open Filter Finset Real ErdosSwarm.Erdos5

local notation "nthPrime" => Nat.nth Nat.Prime

example (n k : ℕ) : k ≤ nthPrime (n + k) - nthPrime n := order_le_primeSpacing n k

example (N h : ℕ) (hh : 0 < h) :
    (((range (N + 1)) ×ˢ Ioc 0 h).filter fun z =>
      nthPrime (z.1 + z.2) - nthPrime z.1 = h).card = primePairCount (nthPrime N) h :=
  card_primeSpacing_eq_primePairCount N hh le_rfl

example (N H L : ℕ) :
    (((range (N + 1)) ×ˢ Ioc 0 L).filter fun z =>
      nthPrime (z.1 + z.2) - nthPrime z.1 ∈ Ioc H L).card =
        ∑ h ∈ Ioc H L, primePairCount (nthPrime N) h :=
  spacingPairCount_eq_sum N H L

example (N H L : ℕ) (orders : Finset ℕ) (hpos : ∀ k ∈ orders, 0 < k) :
    ∑ k ∈ orders, ((range (N + 1)).filter fun n =>
      nthPrime (n + k) - nthPrime n ∈ Ioc H L).card ≤ spacingPairCount N H L :=
  sum_card_primeSpacing_mem_Ioc_le N H L orders hpos

example : ∃ K > (0 : ℝ), ∀ a b : ℝ, 0 ≤ a → a < b → ∀ η > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    (spacingPairCount N ⌊a * log N⌋₊ ⌊b * log N⌋₊ : ℝ) ≤ (K * (b - a) + η) * (N + 1) := by
  obtain ⟨K, hK, h⟩ := exists_spacingPairCount_le
  refine ⟨K, hK, fun a b ha hab η hη => ?_⟩
  filter_upwards [h a b ha hab] with N hN
  exact hN.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hη.le) (by positivity))

-- At the first prime, the length-one spacing ends at 3, beyond the starting cutoff 2.
example : spacingPairCount 0 0 1 = 1 := by
  rw [spacingPairCount_eq_sum, Nat.nth_prime_zero_eq_two]
  decide

example (N H L : ℕ) (h : L ≤ H) : spacingPairCount N H L = 0 := by
  simp [spacingPairCount_eq_sum, Finset.Ioc_eq_empty_of_le h]

-- Both 2 → 5 (order two) and 3 → 5 (order one) have length in (1,3].
example : spacingPairCount 1 1 3 = 2 ∧ primeSpacing 0 2 = 3 ∧ primeSpacing 1 1 = 2 := by
  constructor
  · rw [spacingPairCount_eq_sum, Nat.nth_prime_one_eq_three]
    decide
  · norm_num [primeSpacing]

#print axioms ErdosSwarm.Erdos5.order_le_primeSpacing
#print axioms ErdosSwarm.Erdos5.card_primeSpacing_eq_primePairCount
#print axioms ErdosSwarm.Erdos5.spacingPairCount_eq_sum
#print axioms ErdosSwarm.Erdos5.sum_card_primeSpacing_mem_Ioc_le
#print axioms ErdosSwarm.Erdos5.exists_spacingPairCount_le
