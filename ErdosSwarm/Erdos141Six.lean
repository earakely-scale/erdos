import FormalConjectures.ErdosProblems.«141»
import ErdosSwarm.Erdos141Gaps

/-!
# Six consecutive primes in arithmetic progression

The six primes `121174811 + 30 * j` for `j < 6` give the length-six case of
Erdős Problem 141. Each gap contains 29 composite numbers, so the shared lemma
`ErdosSwarm.Erdos141Gaps.nth_prime_of_gaps` certifies that the terms are consecutive primes.
-/

namespace ErdosSwarm.Erdos141Six

open Erdos141

private theorem term_prime (j : ℕ) (hj : j < 6) : (121174811 + 30 * j).Prime := by
  interval_cases j <;> norm_num

private theorem gap_composite (j k : ℕ) (hj : j < 5) (hk : k < 29) :
    ¬ (121174811 + 30 * j + 1 + k).Prime := by
  interval_cases j <;> interval_cases k <;> norm_num

/-- The progression from 121174811 to 121174961 has common difference 30 and consists
of consecutive primes. -/
theorem six_consecutive :
    ({121174811, 121174841, 121174871, 121174901, 121174931, 121174961} : Set ℕ).IsAPAndPrimeProgressionOfLength 6 := by
  have hap : ({121174811, 121174841, 121174871, 121174901, 121174931, 121174961} : Set ℕ).IsAPOfLengthWith
      6 121174811 30 := by
    constructor
    · norm_num [Set.encard_insert_of_notMem]
    · ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, exists_prop,
        nsmul_eq_mul]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩,
          ⟨3, by decide, rfl⟩, ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
      · rintro ⟨j, hj, rfl⟩
        have : j < 6 := ENat.natCast_lt_natCast.mp hj
        interval_cases j <;> decide
  refine ⟨⟨121174811, 30, hap⟩, Nat.count Nat.Prime 121174811, hap.card, hap.eq.trans ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, exists_prop]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  have hj' : j < 6 := ENat.natCast_lt_natCast.mp hj
  rw [Erdos141Gaps.nth_prime_of_gaps (by norm_num) term_prime
    (fun j k hj hk => gap_composite j k (by omega) (by omega)) j hj']
  simp [Nat.mul_comm]

/-- There exists a length-six arithmetic progression of consecutive primes. -/
theorem exists_six : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 6 :=
  ⟨_, six_consecutive⟩

end ErdosSwarm.Erdos141Six
