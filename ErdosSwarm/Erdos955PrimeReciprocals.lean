import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Prime reciprocals in residue classes for Erdős problem 955

A fixed modulus divides the sum of divisors of an integer with a prime factor
of exponent one in the class `-1` modulo that modulus. To sieve for such factors
one needs finite sets of primes in the class with arbitrarily large reciprocal sum.
We deduce this for every invertible class from the pole of its von Mangoldt series.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

variable {m : ℕ} {a : ZMod m}

private theorem scaled_residueClass_le (a : ZMod m) {t : ℝ} (ht : t ∈ Set.Ioc 0 1)
    (n : ℕ) :
    t * (residueClass a n / (n : ℝ) ^ (1 + t)) ≤
      (if n.Prime ∧ (n : ZMod m) = a then (1 : ℝ) / n else 0) +
      (if n.Prime then 0 else residueClass a n) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod m) = a
    · simp only [hp, ha, and_self, ↓reduceIte, zero_div, add_zero]
      rw [show residueClass a n = Real.log n by
        simp [residueClass, ha, vonMangoldt_apply_prime hp]]
      rw [Real.rpow_add hn', Real.rpow_one, ← mul_div_assoc]
      apply (div_le_div_iff₀ (mul_pos hn' (Real.rpow_pos_of_pos hn' _)) hn').2
      have hlog := (le_div_iff₀ ht.1).1 (Real.log_le_rpow_div hn'.le ht.1)
      simpa only [one_mul, mul_comm t, mul_comm (n : ℝ)] using
        mul_le_mul_of_nonneg_right hlog hn'.le
    · simp [residueClass, hp, ha]
  · simp only [hp, false_and, ↓reduceIte, zero_add]
    have hden : (n : ℝ) ≤ (n : ℝ) ^ (1 + t) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [ht.1])
    calc
      _ ≤ 1 * (residueClass a n / (n : ℝ) ^ (1 + t)) :=
        mul_le_mul_of_nonneg_right ht.2 (by positivity [residueClass_nonneg a n])
      _ ≤ _ := by
        rw [one_mul]
        exact div_le_div_of_nonneg_left (residueClass_nonneg a n) hn' hden

/-- The reciprocals of the primes in an invertible residue class have divergent sum. -/
theorem not_summable_prime_reciprocals_in_residueClass (hm : 0 < m) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod m) = a then (1 : ℝ) / n else 0) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  intro h
  let f (t : ℝ) (n : ℕ) := t * (residueClass a n / (n : ℝ) ^ (1 + t))
  have hI : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT one_pos
  have hterm (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] 0) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hc : ContinuousAt (fun t => f t n) 0 := by
      dsimp [f]
      fun_prop (disch := positivity)
    simpa [f] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hsum : Tendsto (fun t => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by
    have H := tendsto_tsum_of_dominated_convergence (h.add (summable_residueClass_non_primes_div a))
      (g := fun _ => (0 : ℝ)) hterm (hI.mono fun t ht n => by
        change ‖f t n‖ ≤ _
        rw [Real.norm_of_nonneg (show 0 ≤ f t n by
          dsimp [f]
          positivity [ht.1, residueClass_nonneg a n])]
        exact scaled_residueClass_le a ht n)
    simpa using H
  -- After scaling by t the pole at 1 gives a positive lower bound in the limit.
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have htend : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hlower : (m.totient : ℝ)⁻¹ ≤ 0 := by
    apply ge_of_tendsto (show Tendsto (fun t => (∑' n, f t n) + t * C) (𝓝[>] 0) (𝓝 0) by
      simpa using hsum.add (htend.mul_const C))
    filter_upwards [hI] with t ht
    have hCt := hC (x := 1 + t) (show 1 + t ∈ Set.Ioc 1 2 by
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [add_sub_cancel_left] at hCt
    rw [show (∑' n, f t n) = t * ∑' n, residueClass a n / (n : ℝ) ^ (1 + t) from tsum_mul_left]
    have hle := (div_le_iff₀ ht.1).mp (sub_le_iff_le_add.mp hCt)
    linarith
  exact (inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm))).not_ge hlower

/-- Above each cutoff there is a finite set of primes in the residue class
whose reciprocals have sum larger than any prescribed real number. -/
theorem exists_finset_prime_reciprocals_in_residueClass_gt (hm : 0 < m) (ha : IsUnit a)
    (Y : ℕ) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ Y < p ∧ (p : ZMod m) = a) ∧
      B < ∑ p ∈ S, (p : ℝ)⁻¹ := by
  classical
  let f (p : ℕ) := if p.Prime ∧ Y < p ∧ (p : ZMod m) = a then (1 : ℝ) / p else 0
  have hf : ¬ Summable f := by
    intro hs
    apply not_summable_prime_reciprocals_in_residueClass hm ha
    apply hs.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_gt_atTop Y] with p hp
    simp [f, hp]
  have hinfty := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := f) (fun p => by dsimp [f]; split <;> positivity)).mp hf
  obtain ⟨N, hN⟩ := (hinfty.eventually_gt_atTop B).exists
  refine ⟨(range N).filter (fun p => p.Prime ∧ Y < p ∧ (p : ZMod m) = a),
    fun p hp => (mem_filter.mp hp).2, ?_⟩
  simpa only [f, sum_filter, one_div] using hN

end ErdosSwarm.Erdos955
