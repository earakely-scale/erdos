import FormalConjecturesForMathlib.NumberTheory.PrimeGap

/-!
# Erdős #5: the prime gaps telescope

`∑_{n < N} primeGap n = p_N − 2`, where `p_N = Nat.nth Nat.Prime N` and `p_0 = 2`.
-/

namespace ErdosSwarm.Erdos5

open Finset

theorem sum_primeGap (N : ℕ) : ∑ n ∈ Finset.range N, primeGap n = Nat.nth Nat.Prime N - 2 := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  induction N with
  | zero => simp [Nat.nth_prime_zero_eq_two]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, primeGap]
    have h2 : 2 ≤ Nat.nth Nat.Prime N := by
      rw [← Nat.nth_prime_zero_eq_two]; exact hmono.monotone (Nat.zero_le N)
    have h3 : Nat.nth Nat.Prime N < Nat.nth Nat.Prime (N + 1) := hmono (Nat.lt_succ_self N)
    omega

end ErdosSwarm.Erdos5
