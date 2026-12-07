import ErdosSwarm.Erdos252Prefix
import ErdosSwarm.Erdos252StirlingConstant

/-!
# The finite factorial prefix along a prime tuple in Erdős #252

Fix `k ≥ 2` and `n ≥ k²`. If `(k!)^k ∣ n` and each `n/j + 1` is prime for
`1 ≤ j ≤ k`, the first `k` scaled terms equal an integer plus
`sigmaStirlingConstant k` and a nonnegative error of order `1/(n+1)`.
The constant comes from the term of index `j` in the falling-factorial
expansion of `(n+j)^k`. If only the first `k-1` cofactors are prime, an upper
bound `σ k q ≤ (1+η)q^k` for the last cofactor adds at most `(σ k k)η` to the error.
Without such a bound, the prefix is the same integer plus the Stirling constant plus the
exact excess `σₖ(k)(σₖ(q) - 1 - qᵏ)/(n+k)↓k` of the last cofactor, up to `B/(n+1)`.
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

private noncomputable def stirlingModelTerm (k n j : ℕ) : ℝ :=
  ((σ k j * (1 + (n / j + 1) ^ k) : ℕ) : ℝ) / ((n + j).descFactorial j : ℝ)

private theorem term_eq_model_of_prime {k n j : ℕ} (hk : 2 ≤ k) (hj : j ∈ Icc 1 k)
    (hsq : k ^ 2 ≤ n) (hdiv : (k !) ^ k ∣ n) (hp : (n / j + 1).Prime) :
    (σ k (n + j) : ℝ) / ((n + j).descFactorial j : ℝ) = stirlingModelTerm k n j := by
  obtain ⟨hj₀, hjk⟩ := mem_Icc.mp hj
  have hd := (Nat.dvd_factorial hj₀ hjk).trans ((dvd_pow_self _ (by omega : k ≠ 0)).trans hdiv)
  rw [stirlingModelTerm, prime_factor_sigma hj₀ ((Nat.pow_le_pow_left hjk 2).trans hsq) hd hp]

/-- For one model term, the Stirling expansion leaves a positive-denominator
fraction. Its numerator is bounded uniformly after multiplication by `n+1`. -/
private theorem stirling_model_term_approx {k n j : ℕ} (hk : 2 ≤ k) (hj : j ∈ Icc 1 k)
    (hdiv : (k !) ^ k ∣ n) :
    ∃ z : ℕ, let e := stirlingModelTerm k n j - z -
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
  have hdiff : stirlingModelTerm k n j - (↑(a * z) : ℝ) - (a : ℝ) * s / J =
      (a : ℝ) * (((J : ℝ) + r) / (J * D)) := by
    change ((a * (1 + q ^ k) : ℕ) : ℝ) / D - (↑(a * z) : ℝ) - (a : ℝ) * s / J =
      (a : ℝ) * (((J : ℝ) + r) / (J * D))
    push_cast
    calc
      _ = (a : ℝ) * ((1 + (q : ℝ) ^ k) / D - z - (s : ℝ) / J) := by ring
      _ = _ := by rw [herr]
  rw [hdiff]
  exact ⟨by positivity, by simpa only [mul_div_assoc] using
    mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg a)⟩

private theorem stirling_model_approx {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, (k !) ^ k ∣ n → ∃ z : ℤ,
      0 ≤ (∑ j ∈ Icc 1 k, stirlingModelTerm k n j) - z - sigmaStirlingConstant k ∧
        (∑ j ∈ Icc 1 k, stirlingModelTerm k n j) - z - sigmaStirlingConstant k ≤
          B / ((n : ℝ) + 1) := by
  let w (j : ℕ) : ℝ := (σ k j : ℝ) * (stirlingRowSum k + 1 : ℕ)
  have hw : 0 ≤ ∑ j ∈ Icc 1 k, w j := sum_nonneg fun _ _ => by dsimp [w]; positivity
  refine ⟨(∑ j ∈ Icc 1 k, w j) + 1, by linarith, ?_⟩
  intro n hd
  choose! z hlo hhi using fun (j : ℕ) (hj : j ∈ Icc 1 k) =>
    stirling_model_term_approx hk hj hd
  refine ⟨∑ j ∈ Icc 1 k, (z j : ℤ), ?_⟩
  rw [sigmaStirlingConstant]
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

/-- Along the stated prime pattern, the finite prefix differs from an integer plus the
explicit rational Stirling sum by a nonnegative error at most `B/(n+1)`. -/
theorem sigma_tail_prefix_stirling_approx {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Icc 1 k, (n / j + 1).Prime) → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ∧
          sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ≤ B / ((n : ℝ) + 1) := by
  obtain ⟨B, hB, h⟩ := stirling_model_approx hk
  refine ⟨B, hB, fun n hsq hd hp => ?_⟩
  have heq : sigmaTailPrefix k (n + 1) = ∑ j ∈ Icc 1 k, stirlingModelTerm k n j := by
    rw [prefix_eq_sum_descFactorial]
    exact sum_congr rfl fun j hj => term_eq_model_of_prime hk hj hsq hd (hp j hj)
  rw [heq]
  exact h n hd

private theorem one_add_pow_le_sigma {q : ℕ} (hq : 1 < q) (k : ℕ) :
    1 + q ^ k ≤ σ k q := by
  have hsub : {1, q} ⊆ q.divisors := by
    have hq₀ : q ≠ 0 := by omega
    exact insert_subset_iff.mpr ⟨Nat.one_mem_divisors.mpr hq₀,
      singleton_subset_iff.mpr (Nat.mem_divisors_self q hq₀)⟩
  rw [ArithmeticFunction.sigma_apply]
  calc
    1 + q ^ k = ∑ d ∈ {1, q}, d ^ k := by rw [sum_pair hq.ne, one_pow]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

/-- The last term minus its model, through the last cofactor `q = n/k + 1`, coprime to `k`. -/
private theorem last_term_sub_model_eq {k n : ℕ} (hk : 2 ≤ k) (hd : (k !) ^ k ∣ n) :
    (σ k (n + k) : ℝ) / ((n + k).descFactorial k : ℝ) - stirlingModelTerm k n k =
      (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
        ((n + k).descFactorial k : ℝ) := by
  let q := n / k + 1
  have hk₀ : 0 < k := by omega
  have hkk : k * k ∣ n := by
    rw [← pow_two]
    exact (pow_dvd_pow k hk).trans ((pow_dvd_pow_of_dvd (Nat.dvd_factorial hk₀ le_rfl) k).trans hd)
  have hkn := (dvd_mul_right k k).trans hkk
  obtain ⟨u, hu⟩ := (Nat.dvd_div_iff_mul_dvd hkn).mpr hkk
  have hc : k.Coprime q := by
    rw [show q = k * u + 1 by rw [← hu]]
    exact (Nat.coprime_mul_left_add_right k 1 u).mpr (Nat.coprime_one_right k)
  have hσ : σ k (n + k) = σ k k * σ k q := by
    have he : n + k = k * q := by dsimp [q]; rw [mul_add, Nat.mul_div_cancel' hkn, mul_one]
    rw [he, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
  rw [hσ, stirlingModelTerm]
  push_cast
  ring

/-- At the last index `q^k` is at most the whole falling-factorial denominator. -/
private theorem last_term_sub_model {k n : ℕ} (hk : 2 ≤ k) (hsq : k ^ 2 ≤ n)
    (hd : (k !) ^ k ∣ n) {η : ℝ} (hη : 0 ≤ η)
    (hσq : (σ k (n / k + 1) : ℝ) ≤ (1 + η) * (n / k + 1 : ℕ) ^ k) :
    let e := (σ k (n + k) : ℝ) / ((n + k).descFactorial k : ℝ) - stirlingModelTerm k n k
    0 ≤ e ∧ e ≤ (σ k k : ℝ) * η := by
  let q := n / k + 1
  let D := (n + k).descFactorial k
  have hk₀ : 0 < k := by omega
  have hkq : k ≤ n / k := (Nat.le_div_iff_mul_le hk₀).mpr (by simpa only [pow_two] using hsq)
  have hq : 1 < q := by dsimp [q]; omega
  have hlo : 1 + (q : ℝ) ^ k ≤ (σ k q : ℝ) := by exact_mod_cast one_add_pow_le_sigma hq k
  have hD : q ^ k ≤ D := calc
    q ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.div_le_self n k)) k
    _ ≤ D := by
      simpa only [show n + k + 1 - k = n + 1 by omega] using Nat.pow_sub_le_descFactorial (n + k) k
  have hD₀ : (0 : ℝ) < D := by exact_mod_cast (pow_pos (by omega : 0 < q) k).trans_le hD
  have hgap : (σ k q : ℝ) - (1 + (q : ℝ) ^ k) ≤ η * D := calc
    _ ≤ η * (q : ℝ) ^ k := by
      change (σ k q : ℝ) ≤ (1 + η) * (q : ℝ) ^ k at hσq
      linarith only [hσq]
    _ ≤ η * D := mul_le_mul_of_nonneg_left (by exact_mod_cast hD) hη
  dsimp only
  rw [last_term_sub_model_eq hk hd]
  constructor
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hlo)) hD₀.le
  · apply (div_le_iff₀ hD₀).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)

/-- When the first `k-1` cofactors are prime, the prefix minus the model sum is the last
term minus its model. -/
private theorem prefix_sub_model_sum {k n : ℕ} (hk : 2 ≤ k) (hsq : k ^ 2 ≤ n)
    (hd : (k !) ^ k ∣ n) (hp : ∀ j ∈ Ico 1 k, (n / j + 1).Prime) :
    sigmaTailPrefix k (n + 1) - (∑ j ∈ Icc 1 k, stirlingModelTerm k n j) =
      (σ k (n + k) : ℝ) / ((n + k).descFactorial k : ℝ) - stirlingModelTerm k n k := by
  rw [prefix_eq_sum_descFactorial, ← sum_sub_distrib]
  apply sum_eq_single k
  · intro j hj hjk
    rw [term_eq_model_of_prime hk hj hsq hd (hp j
      (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, lt_of_le_of_ne (mem_Icc.mp hj).2 hjk⟩)), sub_self]
  · exact fun h => (h (mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim

/-- If the first `k-1` cofactors are prime and `σ k q ≤ (1+η)q^k` for the last one,
the prefix lies above an integer translate of the Stirling constant and within
`B/(n+1) + (σ k k)η` of it. The same `B` works for every `n` and `η`. -/
theorem sigma_tail_prefix_stirling_approx_last {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → ∀ η : ℝ, 0 ≤ η →
      (σ k (n / k + 1) : ℝ) ≤ (1 + η) * (n / k + 1 : ℕ) ^ k → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ∧
          sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k ≤
            B / ((n : ℝ) + 1) + (σ k k : ℝ) * η := by
  obtain ⟨B, hB, h⟩ := stirling_model_approx hk
  refine ⟨B, hB, fun n hsq hd hp η hη hσq => ?_⟩
  obtain ⟨z, hz₀, hz⟩ := h n hd
  have hdif := prefix_sub_model_sum hk hsq hd hp
  obtain ⟨he₀, he⟩ := last_term_sub_model hk hsq hd hη hσq
  exact ⟨z, by linarith only [hz₀, hdif, he₀], by linarith only [hz, hdif, he]⟩

/-- If the first `k-1` cofactors are prime, the prefix is an integer plus the Stirling
constant plus the exact excess `σₖ(k)(σₖ(q) - 1 - qᵏ)/(n+k)↓k` of the last cofactor
`q = n/k + 1`, up to a nonnegative error at most `B/(n+1)`. -/
theorem sigma_tail_prefix_stirling_approx_last_exact {k : ℕ} (hk : 2 ≤ k) :
    ∃ B > (0 : ℝ), ∀ n : ℕ, k ^ 2 ≤ n → (k !) ^ k ∣ n →
      (∀ j ∈ Ico 1 k, (n / j + 1).Prime) → ∃ z : ℤ,
        0 ≤ sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k -
          (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
            ((n + k).descFactorial k : ℝ) ∧
        sigmaTailPrefix k (n + 1) - z - sigmaStirlingConstant k -
          (σ k k : ℝ) * ((σ k (n / k + 1) : ℝ) - (1 + ((n / k + 1 : ℕ) : ℝ) ^ k)) /
            ((n + k).descFactorial k : ℝ) ≤ B / ((n : ℝ) + 1) := by
  obtain ⟨B, hB, h⟩ := stirling_model_approx hk
  refine ⟨B, hB, fun n hsq hd hp => ?_⟩
  obtain ⟨z, hz₀, hz⟩ := h n hd
  have hdif := prefix_sub_model_sum hk hsq hd hp
  rw [last_term_sub_model_eq hk hd] at hdif
  exact ⟨z, by linarith only [hz₀, hdif], by linarith only [hz, hdif]⟩

end ErdosSwarm.Erdos252
