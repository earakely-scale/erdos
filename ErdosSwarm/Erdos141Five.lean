import FormalConjectures.ErdosProblems.«141»

/-!
# Five consecutive primes in arithmetic progression

The five primes `9843019 + 30 * j` for `j < 5` give the length-five case of
Erdős Problem 141. Each gap contains 29 composite numbers, so the prime count
increases by one from each term to the next.
-/

namespace ErdosSwarm.Erdos141Five

open Erdos141

private theorem term_prime (j : ℕ) (hj : j < 5) : (9843019 + 30 * j).Prime := by
  interval_cases j <;> norm_num

private theorem gap_composite (j k : ℕ) (hj : j < 4) (hk : k < 29) :
    ¬ (9843019 + 30 * j + 1 + k).Prime := by
  interval_cases j <;> interval_cases k <;> norm_num

private theorem count_after_gap (p m : ℕ) (hp : p.Prime)
    (hgap : ∀ k < m, ¬ (p + 1 + k).Prime) :
    Nat.count Nat.Prime (p + 1 + m) = Nat.count Nat.Prime p + 1 := by
  rw [Nat.count_add Nat.Prime (p + 1) m, Nat.count_iff_forall_not.mpr hgap, Nat.add_zero]
  exact Nat.count_succ_eq_succ_count hp

private theorem nth_term (p : ℕ) (hp : ∀ j < 5, (p + 30 * j).Prime)
    (hgap : ∀ j k : ℕ, j < 4 → k < 29 → ¬ (p + 30 * j + 1 + k).Prime)
    (j : ℕ) (hj : j < 5) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + j) = p + 30 * j := by
  suffices Nat.count Nat.Prime (p + 30 * j) = Nat.count Nat.Prime p + j by
    rw [← this, Nat.nth_count (hp j hj)]
  induction j with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    have h : j < 4 := by omega
    calc
      _ = Nat.count Nat.Prime (p + 30 * j + 1 + 29) := by
        apply congrArg (Nat.count Nat.Prime)
        omega
      _ = Nat.count Nat.Prime (p + 30 * j) + 1 :=
        count_after_gap _ 29 (hp j (by omega)) (fun k hk => hgap j k h hk)
      _ = _ := congrArg (· + 1) (ih (by omega))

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
  rw [nth_term 9843019 term_prime gap_composite j hj']
  simp [Nat.mul_comm]

/-- There exists a length-five arithmetic progression of consecutive primes. -/
theorem exists_five : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 5 :=
  ⟨_, five_consecutive⟩

end ErdosSwarm.Erdos141Five
