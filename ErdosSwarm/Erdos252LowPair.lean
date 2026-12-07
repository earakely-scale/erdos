import ErdosSwarm.Erdos252Combination
import ErdosSwarm.Erdos252K0
import ErdosSwarm.Erdos252LowTails
import Mathlib.NumberTheory.PrimeCounting

/-!
# Irrational combinations of the first two divisor series

Write `Sₖ` for the factorial series with numerator `σₖ`. If `a S₀ + b S₁` is rational,
its tail from `p` multiplied by `(p - 1)!` is an integer for every sufficiently large `p`.
For fixed `d > 0` and primes `q` tending to infinity, the scaled tails at `p = d * q` tend
to `b σ₁(d) / d`. For prime `d`, integrality of this limit forces `d ∣ b`.
-/

namespace ErdosSwarm.Erdos252

open Filter Topology
open scoped Nat ArithmeticFunction.sigma
open _root_.Erdos252 (erdos_252_sum)

/-- Every nonzero integer combination of the divisor-count and divisor-sum series is irrational. -/
theorem irrational_zero_one_combination (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    Irrational ((a : ℝ) * erdos_252_sum 0 + (b : ℝ) * erdos_252_sum 1) := by
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := hab.resolve_right (by simp)
    simpa using (show Irrational (erdos_252_sum 0) from k_eq_zero).intCast_mul ha
  rintro ⟨r, hr⟩
  have hInt : ∀ᶠ p : ℕ in atTop, (a : ℝ) * (∑' j, sigmaTailTerm 0 p j) +
      (b : ℝ) * (∑' j, sigmaTailTerm 1 p j) ∈ Set.range ((↑) : ℤ → ℝ) := by
    filter_upwards [eventually_ge_atTop (r.den + 1)] with p hp
    obtain ⟨z, hz⟩ := sum_tails_isInt_of_eq_rat {0, 1} (fun k => if k = 0 then a else b)
      (q := r) (by simpa using hr) (p - 1) (by omega)
    exact ⟨z, by simpa [Nat.sub_add_cancel (show 1 ≤ p by omega)] using hz.symm⟩
  obtain ⟨d, hdb, hd⟩ := Nat.exists_infinite_primes (b.natAbs + 1)
  have hq : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have hp : Tendsto (fun n => d * Nat.nth Nat.Prime n) atTop atTop :=
    hq.const_mul_atTop' hd.pos
  have hlim := ((tendsto_sigma_zero_tail.comp hp).const_mul (a : ℝ)).add
    ((tendsto_sigma_one_tail_prime_mul hd.pos hq (.of_forall Nat.prime_nth_prime)).const_mul
      (b : ℝ))
  simp only [Function.comp_def, mul_zero, zero_add] at hlim
  obtain ⟨z, hz⟩ := Real.isClosed_range_intCast.mem_of_tendsto hlim (hp.eventually hInt)
  have hσ : σ 1 d = d + 1 := by
    rw [ArithmeticFunction.sigma_one_apply, hd.divisors, Finset.sum_pair hd.one_lt.ne, add_comm]
  rw [hσ, Nat.cast_add, Nat.cast_one, ← mul_div_assoc] at hz
  have heq : z * (d : ℤ) = b * ((d : ℤ) + 1) := by
    exact_mod_cast (eq_div_iff (by exact_mod_cast hd.ne_zero : (d : ℝ) ≠ 0)).mp hz
  have hdvd : (d : ℤ) ∣ b := ⟨z - b, by linarith only [heq]⟩
  have hle : d ≤ b.natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hb
  omega

end ErdosSwarm.Erdos252
