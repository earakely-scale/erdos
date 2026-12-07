import ErdosSwarm

/-! Check the two full tails, including the distinct limits at primes and twice odd primes. -/

namespace Erdos252LowTailChecks

open Filter ErdosSwarm.Erdos252
open scoped Nat ArithmeticFunction.sigma Topology

example : Tendsto (fun p : ℕ => ∑' j, sigmaTailTerm 0 p j) atTop (𝓝 0) :=
  tendsto_sigma_zero_tail

example : Tendsto (fun p : ℕ => (∑' j, sigmaTailTerm 1 p j) - (σ 1 p : ℝ) / p)
    atTop (𝓝 0) := tendsto_sigma_one_tail_sub_first

example (d : ℕ) (hd : 0 < d) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hp : ∀ᶠ n in atTop, (q n).Prime) :
    Tendsto (fun n => ∑' j, sigmaTailTerm 1 (d * q n) j) atTop (𝓝 ((σ 1 d : ℝ) / d)) :=
  tendsto_sigma_one_tail_prime_mul hd hq hp

private theorem primes_tendsto : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop

example : Tendsto (fun n => ∑' j, sigmaTailTerm 1 (Nat.nth Nat.Prime n) j) atTop (𝓝 1) := by
  simpa using tendsto_sigma_one_tail_prime_mul (d := 1) (by decide) primes_tendsto
    (Eventually.of_forall Nat.prime_nth_prime)

example : Tendsto (fun n : ℕ => ∑' j, sigmaTailTerm 1 (2 * Nat.nth Nat.Prime (n + 1)) j)
    atTop (𝓝 (3 / 2 : ℝ)) := by
  have hd : σ 1 2 = 3 := by
    norm_num [ArithmeticFunction.sigma_one_apply, Nat.prime_two.divisors]
  simpa [hd, Function.comp_def] using tendsto_sigma_one_tail_prime_mul (d := 2) (by decide)
    (primes_tendsto.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n => Nat.prime_nth_prime (n + 1))

#print axioms ErdosSwarm.Erdos252.tendsto_sigma_zero_tail
#print axioms ErdosSwarm.Erdos252.tendsto_sigma_one_tail_sub_first
#print axioms ErdosSwarm.Erdos252.tendsto_sigma_one_tail_prime_mul

end Erdos252LowTailChecks
