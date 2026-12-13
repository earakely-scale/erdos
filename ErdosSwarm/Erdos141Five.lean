import FormalConjectures.ErdosProblems.«141»
import ErdosSwarm.Erdos141Gaps

/-!
# Five consecutive primes in arithmetic progression

The five primes `9843019 + 30 * j` for `j < 5` give the length-five case of
Erdős Problem 141. Each gap contains 29 composite numbers, so the shared lemma
`ErdosSwarm.Erdos141Gaps.nth_prime_of_gaps` certifies that the terms are consecutive primes.
-/

namespace ErdosSwarm.Erdos141Five

open Erdos141

private theorem term_prime (j : ℕ) (hj : j < 5) : (9843019 + 30 * j).Prime := by
  interval_cases j <;> norm_num

private theorem gap_composite (j k : ℕ) (hj : j < 4) (hk : k < 29) :
    ¬ (9843019 + 30 * j + 1 + k).Prime := by
  interval_cases j <;> interval_cases k <;> norm_num

/-- The progression from 9843019 to 9843139 has common difference 30 and consists
of consecutive primes. -/
theorem five_consecutive :
    ({9843019, 9843049, 9843079, 9843109, 9843139} : Set ℕ).IsAPAndPrimeProgressionOfLength 5 := by
  have hap : ({9843019, 9843049, 9843079, 9843109, 9843139} : Set ℕ).IsAPOfLengthWith
      5 9843019 30 := by
    constructor
    · norm_num [Set.encard_insert_of_notMem]
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop,
        nsmul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩,
          ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩]
      · rintro ⟨j, hj, rfl⟩
        have : j < 5 := ENat.natCast_lt_natCast.mp hj
        interval_cases j <;> decide
  refine ⟨⟨9843019, 30, hap⟩, Nat.count Nat.Prime 9843019, hap.card, hap.eq.trans ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hj' : j < 5 := ENat.natCast_lt_natCast.mp hj
  rw [Erdos141Gaps.nth_prime_of_gaps (by norm_num) term_prime
    (fun j k hj hk => gap_composite j k (by omega) (by omega)) j hj']
  simp [Nat.mul_comm]

/-- There exists a length-five arithmetic progression of consecutive primes. -/
theorem exists_five : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 5 :=
  ⟨_, five_consecutive⟩

end ErdosSwarm.Erdos141Five
