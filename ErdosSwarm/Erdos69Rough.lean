import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Rough composite dilations for Erdős problem 69

The primorial supplies pairwise coprime dilations. Its exponential size bound
keeps the reciprocal sum of each dilation's prime factors small.
-/

namespace ErdosSwarm.Erdos69

/-- A positive dilation congruent to one modulo the primorial of the cutoff. -/
def dilation (cutoff digit : ℕ) : ℕ := 1 + primorial cutoff * (digit + 1)

theorem dilation_pos (cutoff digit : ℕ) : 0 < dilation cutoff digit := by
  simp [dilation]

theorem cutoff_lt_of_prime_dvd_dilation {cutoff digit p : ℕ}
    (hp : p.Prime) (hd : p ∣ dilation cutoff digit) : cutoff < p := by
  by_contra! h
  have hP : p ∣ primorial cutoff := hp.dvd_primorial_iff.mpr h
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_of_dvd_left hP _)).mp hd)

theorem dilation_coprime {cutoff i j : ℕ} (hi : i < cutoff) (hj : j < cutoff) (hne : i ≠ j) :
    (dilation cutoff i).Coprime (dilation cutoff j) := by
  wlog hij : i < j generalizing i j
  · exact (this hj hi (Ne.symm hne) (by omega)).symm
  by_contra h
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hlarge := cutoff_lt_of_prime_dvd_dilation hp hpi
  have hsum : dilation cutoff j = dilation cutoff i + primorial cutoff * (j - i) := by
    simp only [dilation]
    have heq : j + 1 = i + 1 + (j - i) := by omega
    rw [heq, Nat.mul_add, Nat.add_assoc]
  have hprod : p ∣ primorial cutoff * (j - i) :=
    (Nat.dvd_add_right hpi).mp (hsum ▸ hpj)
  rcases hp.dvd_mul.mp hprod with hpP | hpd
  · exact (not_le_of_gt hlarge) (hp.dvd_primorial_iff.mp hpP)
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hpd
    omega

theorem dilation_le_eight_pow {cutoff digit : ℕ} (hd : digit < cutoff) :
    dilation cutoff digit ≤ 8 ^ cutoff := by
  unfold dilation
  calc
    _ ≤ 4 ^ cutoff + 4 ^ cutoff * (digit + 1) :=
      Nat.add_le_add (Nat.one_le_pow _ _ (by decide)) (Nat.mul_le_mul_right _ (primorial_le_four_pow _))
    _ = 4 ^ cutoff * (digit + 2) := by ring
    _ ≤ 4 ^ cutoff * 2 ^ cutoff :=
      Nat.mul_le_mul_left _ (by have := (Nat.lt_two_pow_self : cutoff < 2 ^ cutoff); omega)
    _ = 8 ^ cutoff := by rw [← mul_pow]; norm_num

private theorem card_primeFactors_dilation_mul_log_le {cutoff digit : ℕ}
    (hc : 1 < cutoff) (hd : digit < cutoff) :
    ((dilation cutoff digit).primeFactors.card : ℝ) * Real.log (cutoff : ℝ) ≤
      (cutoff : ℝ) * Real.log 8 := by
  let a := dilation cutoff digit
  have ha : 0 < a := dilation_pos _ _
  have hlarger (p : ℕ) (hp : p ∈ a.primeFactors) : cutoff < p := by
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact cutoff_lt_of_prime_dvd_dilation hprime hdvd
  have hpow : cutoff ^ a.primeFactors.card ≤ a := calc
    _ = ∏ _p ∈ a.primeFactors, cutoff := by simp
    _ ≤ ∏ p ∈ a.primeFactors, p := Finset.prod_le_prod' fun p hp ↦ (hlarger p hp).le
    _ ≤ a := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
  have hlow : (cutoff : ℝ) ^ a.primeFactors.card ≤ a := by exact_mod_cast hpow
  have hupp : (a : ℝ) ≤ (8 : ℝ) ^ cutoff := by exact_mod_cast dilation_le_eight_pow hd
  have hlog := Real.log_le_log (by positivity : 0 < (cutoff : ℝ) ^ a.primeFactors.card)
    (hlow.trans hupp)
  simpa only [Real.log_pow] using hlog

/-- The number of prime factors has a linear bound in the cutoff. -/
theorem card_primeFactors_dilation_le {cutoff digit : ℕ}
    (hc : 1 < cutoff) (hd : digit < cutoff) : (dilation cutoff digit).primeFactors.card ≤ 3 * cutoff := by
  have hcR : (2 : ℝ) ≤ cutoff := by exact_mod_cast hc
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hcR
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h := card_primeFactors_dilation_mul_log_le hc hd
  rw [hlog8] at h
  have hcard : (0 : ℝ) ≤ (dilation cutoff digit).primeFactors.card := by positivity
  have hle := (mul_le_mul_of_nonneg_left hlog hcard).trans h
  have hres : ((dilation cutoff digit).primeFactors.card : ℝ) ≤ 3 * (cutoff : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    linarith
  exact_mod_cast hres

/-- The reciprocal weight of the prime factors of a dilation tends to zero with the cutoff. -/
theorem sum_reciprocal_primeFactors_dilation_le {cutoff digit : ℕ}
    (hc : 1 < cutoff) (hd : digit < cutoff) :
    (∑ p ∈ (dilation cutoff digit).primeFactors, (1 : ℝ) / p) ≤
      Real.log 8 / Real.log (cutoff : ℝ) := by
  let a := dilation cutoff digit
  have hlarger (p : ℕ) (hp : p ∈ a.primeFactors) : cutoff < p :=
    cutoff_lt_of_prime_dvd_dilation (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1
  have hlogCard := card_primeFactors_dilation_mul_log_le hc hd
  have hcR : (1 : ℝ) < cutoff := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < cutoff := by linarith
  calc
    _ ≤ ∑ _p ∈ a.primeFactors, (1 : ℝ) / cutoff := by
      apply Finset.sum_le_sum
      intro p hp
      apply one_div_le_one_div_of_le hcpos
      exact_mod_cast (hlarger p hp).le
    _ = (a.primeFactors.card : ℝ) / cutoff := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hcpos (Real.log_pos hcR)).mpr
      simpa only [mul_comm (Real.log 8)] using hlogCard

end ErdosSwarm.Erdos69
