import ErdosSwarm.Erdos252CoprimeCofactor
import ErdosSwarm.Erdos252PrimeTuples

/-!
# The prime `(k - 1)`-tuples hypothesis in Erdős #252

Choose a positive integer `M` and take multiples `n` of `(k!)^k · k · M!`.
The tuple hypothesis makes `n/j + 1` prime for `1 ≤ j < k` at arbitrarily large
such multiples. The last cofactor `q = n/k + 1` is coprime to `M!`, so its
divisor sum is at most `(1 + 1/M) q^k`. The Stirling-prefix error is then
at most `B/(n+1) + σₖ(k)/M`. Choosing `M` and then `n` large proves that
`∑' n, σₖ(n)/n!` is irrational for every `k ≥ 2` under that hypothesis.
-/

namespace ErdosSwarm.Erdos252

open Finset
open scoped Nat ArithmeticFunction.sigma

/-- Arbitrarily large cutoffs with the first `k - 1` prime cofactors and the
two divisibilities used to control the finite prefix. -/
theorem stirling_pattern_of_pred_prime_tuples {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) (M N : ℕ) :
    ∃ n ≥ N, (k !) ^ k ∣ n ∧ k * M ! ∣ n ∧ ∀ j ∈ Ico 1 k, (n / j + 1).Prime := by
  let D := (k !) ^ k * (k * M !)
  have hbase : (k !) ^ k ∣ D := dvd_mul_right _ _
  have hrough : k * M ! ∣ D := dvd_mul_left _ _
  have hD : 0 < D := by dsimp [D]; positivity
  have hdvd (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) : j ∣ D := by
    obtain ⟨hj₀, hjk⟩ := mem_Icc.mp hj
    exact ((Nat.dvd_factorial hj₀ (by omega : j ≤ k)).trans
      (dvd_pow_self _ (by omega : k ≠ 0))).trans hbase
  obtain ⟨n, hn, hDn, hp'⟩ := prime_tuple_pattern_on_multiples hD hdvd hp N
  refine ⟨n, hn, hbase.trans hDn, hrough.trans hDn, fun j hj => hp' j ?_⟩
  obtain ⟨hj₀, hjk⟩ := mem_Ico.mp hj
  exact mem_Icc.mpr ⟨hj₀, by omega⟩

/-- The prime `(k - 1)`-tuples hypothesis implies irrationality of the
divisor-power factorial series of exponent `k` for every `k ≥ 2`. -/
theorem irrational_of_pred_prime_tuples {k : ℕ} (hk : 2 ≤ k)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) :
    Irrational (_root_.Erdos252.erdos_252_sum k) := by
  obtain ⟨B, hB, happrox⟩ := sigma_tail_prefix_stirling_approx_last hk
  apply irrational_of_prefix_approaches_nonint hk (C := (sigmaStirlingConstant k : ℝ))
    (fun z h => sigmaStirlingConstant_ne_int hk z (by exact_mod_cast h))
  intro ε hε N
  obtain ⟨M, hM⟩ := exists_nat_gt ((B + (σ k k : ℝ)) / ε)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMnat : 0 < M := by exact_mod_cast hMpos
  obtain ⟨n, hn, hbase, hrough, hprime⟩ :=
    stirling_pattern_of_pred_prime_tuples hk hp M (max N (max (k ^ 2) M))
  obtain ⟨z, hzlo, hzhi⟩ := happrox n (by omega) hbase hprime (1 / M) (by positivity)
    (sigma_cofactor_le hk hMnat hrough).2
  refine ⟨n, le_of_max_le_left hn, z, hzlo, hzhi.trans ?_⟩
  have hMn : (M : ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  calc
    B / ((n : ℝ) + 1) + (σ k k : ℝ) * (1 / M)
        ≤ B / M + (σ k k : ℝ) * (1 / M) := by
          gcongr
          linarith
    _ = (B + (σ k k : ℝ)) / M := by ring
    _ ≤ ε := (div_le_iff₀ hMpos).mpr (by simpa only [mul_comm] using
      ((div_lt_iff₀ hε).mp hM).le)

end ErdosSwarm.Erdos252
