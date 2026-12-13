import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs

/-!
# Prime indices along an arithmetic progression with composite gaps

If `p, p + d, …, p + d * (L - 1)` are prime and every number strictly between two
consecutive terms is composite, then these terms are consecutive primes: the term
`p + d * j` is the prime with zero-based index `Nat.count Nat.Prime p + j`. The
progression witnesses for Erdős Problem 141 use this to certify that their terms are
consecutive primes.
-/

namespace ErdosSwarm.Erdos141Gaps

/-- If `p` is prime and none of the `m` numbers after it is prime, then counting the
primes below `p + 1 + m` adds exactly one to the count below `p`. -/
theorem count_after_gap {p m : ℕ} (hp : p.Prime) (hgap : ∀ k < m, ¬ (p + 1 + k).Prime) :
    Nat.count Nat.Prime (p + 1 + m) = Nat.count Nat.Prime p + 1 := by
  rw [Nat.count_add Nat.Prime (p + 1) m, Nat.count_iff_forall_not.mpr hgap, Nat.add_zero]
  exact Nat.count_succ_eq_succ_count hp

/-- The terms `p + d * j` (`j < L`) of an arithmetic progression of primes whose gaps
contain no prime are consecutive primes: `p + d * j` has prime index
`Nat.count Nat.Prime p + j`. -/
theorem nth_prime_of_gaps {p d L : ℕ} (hd : 0 < d) (hp : ∀ j < L, (p + d * j).Prime)
    (hgap : ∀ j k : ℕ, j + 1 < L → k < d - 1 → ¬ (p + d * j + 1 + k).Prime)
    (j : ℕ) (hj : j < L) :
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + j) = p + d * j := by
  suffices Nat.count Nat.Prime (p + d * j) = Nat.count Nat.Prime p + j by
    rw [← this, Nat.nth_count (hp j hj)]
  induction j with
  | zero => simp only [Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    have hsplit : p + d * (j + 1) = p + d * j + 1 + (d - 1) := by
      rw [Nat.mul_succ]
      omega
    rw [hsplit, count_after_gap (hp j (by omega)) (fun k hk => hgap j k hj hk),
      ih (by omega), Nat.add_assoc]

end ErdosSwarm.Erdos141Gaps
