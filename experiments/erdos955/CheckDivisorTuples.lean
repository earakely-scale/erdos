import ErdosSwarm

/-! Root-import checks for the finite divisor-window cover. -/

namespace CheckDivisorTuples

open Finset ErdosSwarm.Erdos955

example {X A B Y Z S M k n d : ℕ} (hYZ : Y ≤ Z) (hMA : M ≤ A)
    (hn : 0 < n) (hnX : n ≤ X) (hsize : M * B < n) (hZ : smallPrimePart Z n ≤ M)
    (hY : smallPrimePart Y n ≤ S) (hk : largePrimeCount Y n ≤ k)
    (hsq : ∀ r : ℕ, r.Prime → Y < r → ¬r ^ 2 ∣ n)
    (hdn : d ∣ n) (hAd : A < d) (hdB : d ≤ B) :
    ∃ m v p q u : ℕ, n = m * p * q ∧ d = p * u * v ∧ p.Prime ∧ Z < p ∧ p ∣ d ∧
      q.Prime ∧ Z < q ∧ q ∣ n / d ∧ p ≠ q ∧ 1 ≤ u ∧ u ≤ S ∧ v ∈ largePrimeProducts Y m ∧
      1 ≤ m ∧ m ≤ X ∧ largePrimeCount Y m ≤ k ∧ A < p * v * S ∧ p * v ≤ B := by
  obtain ⟨m, v, p, q, u, ht, hnprod, hdprod, hpd, hqe, hpq, _, hu, huS⟩ :=
    exists_divisorWindowTuple hYZ hMA (mem_Ioc.mpr ⟨hn, hnX⟩) hsize hZ hY hk hsq hdn
      (mem_Ioc.mpr ⟨hAd, hdB⟩)
  obtain ⟨hm, hmX, hmk, hv, hp, hZp, hA, hB, hq, hZq, _⟩ := mem_divisorWindowTuples.mp ht
  exact ⟨m, v, p, q, u, hnprod, hdprod, hp, hZp, hpd, hq, hZq, hqe, hpq,
    hu, huS, hv, hm, hmX, hmk, hA, hB⟩

example {m Y k : ℕ} (h : largePrimeCount Y m ≤ k) : (largePrimeProducts Y m).card ≤ 2 ^ k :=
  card_largePrimeProducts_le h

example {X A B Y Z S M k : ℕ} (hYZ : Y ≤ Z) (hMA : M ≤ A) :
    (goodDivisorWindowInputs X A B Y Z S M k).card ≤
      ∑ m ∈ (Ioc 0 X).filter (fun m => largePrimeCount Y m ≤ k),
        ∑ v ∈ largePrimeProducts Y m,
          ∑ p ∈ (Ioc Z (B / v)).filter (fun p => p.Prime ∧ A < p * v * S),
            ((Ioc Z (X / (m * p))).filter Nat.Prime).card :=
  (card_goodDivisorWindowInputs_le hYZ hMA).trans_eq (card_divisorWindowTuples ..)

example : 2310 ∈ goodDivisorWindowInputs 3025 35 55 2 5 4 30 4 := by
  rw [goodDivisorWindowInputs, mem_filter]
  exact ⟨mem_Ioc.mpr (by decide), by decide, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, 42, Nat.mem_divisors.mpr (by decide), mem_Ioc.mpr (by decide)⟩

private def represents2310 (d v p q u : ℕ) : Prop :=
  d ∈ Ioc 35 55 ∧ d ∣ 2310 ∧ ⟨30, v, p, q⟩ ∈ divisorWindowTuples 3025 35 55 2 5 4 4 ∧
  2310 = 30 * p * q ∧ d = p * u * v ∧ p ∣ d ∧ q ∣ 2310 / d ∧ p ≠ q ∧
  u = smallPrimePart 2 (d / p) ∧ 1 ≤ u ∧ u ≤ 4

-- Both divisors give the same input. The second lies at the included upper endpoint.
example : represents2310 42 3 7 11 2 ∧ represents2310 55 5 11 7 1 := by
  simp only [represents2310, mem_divisorWindowTuples, mem_Ioc]
  decide +kernel

-- Enumerate the entire window to compare its two counts with the Python checker.
#guard (goodDivisorWindowInputs 3025 35 55 2 5 4 30 4).card == 148
#guard (divisorWindowTuples 3025 35 55 2 5 4 4).card == 1521

-- This small row of the paper's checker counts inputs with multiplicity one.
example : (goodDivisorWindowInputs 36 4 6 2 2 2 2 3).card = 3 ∧
    (divisorWindowTuples 36 4 6 2 2 2 3).card = 12 := by decide +kernel

example (X A Y Z S M k : ℕ) : goodDivisorWindowInputs X A A Y Z S M k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨_, _, _, _, _, _, d, _, hd⟩ := mem_goodDivisorWindowInputs.mp hn
  exact (mem_Ioc.mp hd).1.not_ge (mem_Ioc.mp hd).2

-- The containing tuple set allows equal marked primes even for an empty divisor window.
example : ⟨1, 1, 5, 5⟩ ∈ divisorWindowTuples 100 10 10 2 3 3 4 := by
  rw [mem_divisorWindowTuples]
  decide +kernel

#print axioms smallPrimePart_mul_prod_largePrimeFactors
#print axioms card_largePrimeProducts_le
#print axioms exists_divisorWindowTuple
#print axioms goodDivisorWindowInputs_subset_image
#print axioms card_goodDivisorWindowInputs_le
#print axioms card_divisorWindowTuples

end CheckDivisorTuples
