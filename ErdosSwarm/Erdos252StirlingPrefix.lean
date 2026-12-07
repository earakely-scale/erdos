import ErdosSwarm.Erdos252Prefix
import ErdosSwarm.Erdos252StirlingConstant

/-!
# The finite factorial prefix along a prime tuple in Erdős #252

Fix `k ≥ 2` and `n ≥ k²`. If `(k!)^k ∣ n` and each `n/j + 1` is prime for
`1 ≤ j ≤ k`, the first `k` scaled terms equal an integer plus
`sigmaStirlingConstant k` and a nonnegative error of order `1/(n+1)`.
The constant comes from the term of index `j` in the falling-factorial
expansion of `(n+j)^k`.
-/

namespace ErdosSwarm.Erdos252

open Finset
open scoped Nat ArithmeticFunction.sigma

private def stirlingRowSum (k : ℕ) : ℕ := ∑ i ∈ range (k + 1), k.stirlingSecond i

/-- Each factor missing from a shorter falling factorial is at least `n+1`. -/
private theorem descFactorial_step_le {n i j : ℕ} (hij : i < j) :
    (n + 1) * (n + j).descFactorial i ≤ (n + j).descFactorial j := by
  rw [← Nat.descFactorial_mul_descFactorial (n := n + j) hij.le]
  apply Nat.mul_le_mul_right
  have h := Nat.pow_sub_le_descFactorial (n + j - i) (j - i)
  rw [show n + j - i + 1 - (j - i) = n + 1 by omega] at h
  exact (Nat.le_self_pow (by omega : j - i ≠ 0) (n + 1)).trans h

/-- Indices below `j` give the small remainder. At higher indices the extra
falling factorial is divisible by `n`, and hence by `j^k`. -/
private theorem descFactorial_split {k n j : ℕ} (hd : j ^ k ∣ n) (i : ℕ) :
    ∃ z r : ℕ, (n + j).descFactorial i =
        (j ^ k * z + (if i = j then 1 else 0)) * (n + j).descFactorial j + r ∧
      (n + 1) * r ≤ (n + j).descFactorial j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨0, _, by simp [h.ne], descFactorial_step_le h⟩
  · exact ⟨0, 0, by simp, by simp⟩
  have hn : n ∣ n.descFactorial (i - j) := by
    rw [← Nat.descFactorial_mul_descFactorial (n := n) (by omega : 1 ≤ i - j),
      Nat.descFactorial_one]
    exact dvd_mul_left _ _
  obtain ⟨z, hz⟩ := hd.trans hn
  refine ⟨z, 0, ?_, by simp⟩
  rw [← Nat.descFactorial_mul_descFactorial (n := n + j) h.le, Nat.add_sub_cancel, hz]
  simp [h.ne']

private theorem stirling_power_split {k n j : ℕ} (hjk : j ≤ k) (hd : j ^ k ∣ n) :
    ∃ z r : ℕ, (n + j) ^ k =
        (j ^ k * z + k.stirlingSecond j) * (n + j).descFactorial j + r ∧
      (n + 1) * r ≤ stirlingRowSum k * (n + j).descFactorial j := by
  choose z r he hr using descFactorial_split hd
  let D := (n + j).descFactorial j
  refine ⟨∑ i ∈ range (k + 1), k.stirlingSecond i * z i,
    ∑ i ∈ range (k + 1), k.stirlingSecond i * r i, ?_, ?_⟩
  · calc
      (n + j) ^ k = _ := pow_eq_sum_stirlingSecond_mul_descFactorial (n + j) k
      _ = ∑ i ∈ range (k + 1), (k.stirlingSecond i * z i * j ^ k * D +
          (if i = j then k.stirlingSecond i else 0) * D + k.stirlingSecond i * r i) := by
        apply sum_congr rfl
        intro i _
        rw [he i]
        dsimp [D]
        split_ifs <;> ring
      _ = _ := by
        simp only [sum_add_distrib, ← sum_mul, sum_ite_eq',
          if_pos (mem_range.mpr (Nat.lt_succ_of_le hjk))]
        dsimp [D]
        ring
  · rw [mul_sum, stirlingRowSum, sum_mul]
    apply sum_le_sum
    intro i _
    calc
      (n + 1) * (k.stirlingSecond i * r i) = k.stirlingSecond i * ((n + 1) * r i) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (hr i)

private theorem prefix_eq_sum_descFactorial (k n : ℕ) :
    sigmaTailPrefix k (n + 1) = ∑ j ∈ Icc 1 k,
      (σ k (n + j) : ℝ) / ((n + j).descFactorial j : ℝ) := by
  rw [sigmaTailPrefix, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [add_comm 1 i]
  have hf : n ! * (n + (i + 1)).descFactorial (i + 1) = (n + (i + 1))! := by
    simpa only [Nat.add_sub_cancel] using
      (Nat.factorial_mul_descFactorial (n := n + (i + 1)) (k := i + 1) (by omega))
  rw [sigmaTailTerm, show n + 1 + i = n + (i + 1) by omega, Nat.add_sub_cancel, ← hf,
    Nat.cast_mul]
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  field_simp

private theorem prime_factor_sigma {k n j : ℕ} (hj : 0 < j) (hsq : j ^ 2 ≤ n) (hd : j ∣ n)
    (hp : (n / j + 1).Prime) :
    σ k (n + j) = σ k j * (1 + (n / j + 1) ^ k) := by
  have hle : j ≤ n / j := (Nat.le_div_iff_mul_le hj).mpr (by simpa only [pow_two] using hsq)
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj (Nat.lt_succ_of_le hle))).symm
  have he : n + j = j * (n / j + 1) := by rw [mul_add, Nat.mul_div_cancel' hd, mul_one]
  have hprime : σ k (n / j + 1) = 1 + (n / j + 1) ^ k := by
    rw [ArithmeticFunction.sigma_apply, hp.divisors, sum_pair hp.one_lt.ne, one_pow]
  rw [he, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hprime]

/-- For one prime index, the Stirling expansion leaves a positive-denominator
fraction. Its numerator is bounded uniformly after multiplication by `n+1`. -/
private theorem prime_term_approx {k n j : ℕ} (hk : 2 ≤ k) (hj : j ∈ Icc 1 k) (hsq : k ^ 2 ≤ n)
    (hdiv : (k !) ^ k ∣ n) (hp : (n / j + 1).Prime) :
    ∃ z : ℕ, let e := (σ k (n + j) : ℝ) / ((n + j).descFactorial j : ℝ) - z -
        (σ k j : ℝ) * k.stirlingSecond j / (j ^ k : ℕ)
      0 ≤ e ∧ e ≤ (σ k j : ℝ) * (stirlingRowSum k + 1 : ℕ) / (n + 1 : ℕ) := by
  obtain ⟨hj₀, hjk⟩ := mem_Icc.mp hj
  have hd := (pow_dvd_pow_of_dvd (Nat.dvd_factorial hj₀ hjk) k).trans hdiv
  have hjn : j ∣ n := (dvd_pow_self j (by omega : k ≠ 0)).trans hd
  let J := j ^ k
  let D := (n + j).descFactorial j
  let q := n / j + 1
  let s := k.stirlingSecond j
  let a := σ k j
  have hσ : σ k (n + j) = a * (1 + q ^ k) :=
    prime_factor_sigma hj₀ ((Nat.pow_le_pow_left hjk 2).trans hsq) hjn hp
  have hjq : j * q = n + j := by dsimp [q]; rw [mul_add, Nat.mul_div_cancel' hjn, mul_one]
  obtain ⟨z, r, he, hr⟩ := stirling_power_split hjk hd
  have hQ : J * q ^ k = (J * z + s) * D + r := by
    change j ^ k * q ^ k = _
    rw [← mul_pow, hjq]
    exact he
  have hQ' : (J : ℝ) * (q : ℝ) ^ k = ((J : ℝ) * z + s) * D + r := by exact_mod_cast hQ
  have hJ : 0 < J := pow_pos hj₀ k
  have hD : n + 1 ≤ D := by
    simpa only [Nat.descFactorial_zero, mul_one] using descFactorial_step_le (n := n) hj₀
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have hD' : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have herr : (1 + (q : ℝ) ^ k) / D - z - (s : ℝ) / J =
      ((J : ℝ) + r) / (J * D) := by
    field_simp
    linear_combination hQ'
  have hbound : (J + r) * (n + 1) ≤ (stirlingRowSum k + 1) * (J * D) := calc
    (J + r) * (n + 1) = J * (n + 1) + (n + 1) * r := by ring
    _ ≤ J * D + stirlingRowSum k * D := Nat.add_le_add (Nat.mul_le_mul_left _ hD) hr
    _ ≤ J * D + J * (stirlingRowSum k * D) :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hJ) _
    _ = _ := by ring
  have hsmall : ((J : ℝ) + r) / (J * D) ≤ (stirlingRowSum k + 1 : ℕ) / (n + 1 : ℕ) := by
    apply (div_le_div_iff₀ (mul_pos hJ' hD') (by positivity)).2
    exact_mod_cast hbound
  refine ⟨a * z, ?_⟩
  dsimp only
  have hdiff : (σ k (n + j) : ℝ) / D - (↑(a * z) : ℝ) - (a : ℝ) * s / J =
      (a : ℝ) * (((J : ℝ) + r) / (J * D)) := by
    rw [hσ]
    push_cast
    calc
      _ = (a : ℝ) * ((1 + (q : ℝ) ^ k) / D - z - (s : ℝ) / J) := by ring
      _ = _ := by rw [herr]
  rw [hdiff]
  exact ⟨by positivity, by simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg a)⟩

/-- Along the stated prime pattern, the finite prefix differs from an integer plus the
explicit rational Stirling sum by a nonnegative error at most `B/(n+1)`. -/
theorem sigma_tail_prefix_stirling_approx {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Icc 1 k, (n / j + 1).Prime) → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ∧
          sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ≤ B / ((n : ℝ) + 1) := by
  let w (j : ℕ) : ℝ := (σ k j : ℝ) * (stirlingRowSum k + 1 : ℕ)
  have hw : 0 ≤ ∑ j ∈ Icc 1 k, w j := sum_nonneg fun _ _ => by dsimp [w]; positivity
  refine ⟨(∑ j ∈ Icc 1 k, w j) + 1, by linarith, ?_⟩
  intro n hsq hd hp
  choose! z hlo hhi using fun j hj => prime_term_approx hk hj hsq hd (hp j hj)
  refine ⟨∑ j ∈ Icc 1 k, (z j : ℤ), ?_⟩
  rw [prefix_eq_sum_descFactorial, sigmaStirlingConstant]
  push_cast
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  constructor
  · exact sum_nonneg fun j hj => by simpa only [Nat.cast_pow] using hlo j hj
  · calc
      _ ≤ ∑ j ∈ Icc 1 k, w j / ((n : ℝ) + 1) := by
        apply sum_le_sum
        intro j hj
        simpa only [w, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hhi j hj
      _ = _ / ((n : ℝ) + 1) := (sum_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end ErdosSwarm.Erdos252
