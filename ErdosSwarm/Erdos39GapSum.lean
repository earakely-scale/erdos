import ErdosSwarm.Erdos39GapSumTriangular

/-!
# A local quadratic bound for gaps in infinite Sidon sets (Erdős Problem 39)

The triangular bound on the sum of `k` consecutive gaps gives the same quadratic estimate
as `sq_le_four_mul_nth_of_isSidon` starting at any index `n`.
-/

namespace ErdosSwarm.Erdos39

/-- Any `k` consecutive gaps of an infinite Sidon set sum to at least `k² / 4`. -/
theorem sq_le_four_mul_nth_add_sub_nth_of_isSidon {A : Set ℕ} (hA : IsSidon A)
    (hi : A.Infinite) (n k : ℕ) :
    k ^ 2 ≤ 4 * (Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n) := by
  have h := mul_succ_le_two_mul_nth_add_sub_nth_of_isSidon hA hi n k
  rw [Nat.mul_succ] at h
  rw [sq]
  omega

end ErdosSwarm.Erdos39
