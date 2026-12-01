import ErdosSwarm.Erdos69Construction
import ErdosSwarm.Erdos69RationalPhase

/-!
# Reduction to cancellation of a finite phase average

This combines the progression construction with the quantitative overlap
bound. The remaining input is an unconditional bound for the phase average.
-/

namespace ErdosSwarm.Erdos69

open scoped ArithmeticFunction.omega

theorem labelDigit_toNat_lt {m P : ℕ} (hP : 49 ^ m ≤ P) (i : PatternLabel m) :
    (labelDigit m i).toNat < P := by
  have hi : labelDigit m i < (P : ℤ) :=
    (labelDigit_bounds m i).2.trans_le (by exact_mod_cast hP)
  have hcast : ((labelDigit m i).toNat : ℤ) < (P : ℤ) := by
    rwa [Int.toNat_of_nonneg (labelDigit_bounds m i).1]
  exact_mod_cast hcast

/-- The modulus of the progression for the whole labelled pattern. -/
def patternModulus (m P : ℕ) : ℕ := ∏ i, patternDilation m P i

/-- The phase averaged over the first `M` points of the labelled progression. -/
noncomputable def patternAverage (m P x M q : ℕ) : ℂ :=
  (∑ t ∈ Finset.range M, binaryPhase ((q : ℝ) * signedDilatedTail (labelSign m)
    (patternDilation m P)
    (fun i ↦ (x + patternModulus m P * t - patternResidue m P i) / patternDilation m P i))) / M

/-- Explicit bound for the overlap contribution to the phase average. -/
noncomputable def patternCorrectionBound (m P M q : ℕ) : ℝ :=
  4 * Real.pi * q * 36 ^ m * (Real.log 8 / Real.log (P : ℝ) + 3 * P / M)

private theorem sum_pattern_primeFactors_bound {m P M : ℕ} (hP : 1 < P) (hP' : 49 ^ m ≤ P)
    (i : PatternLabel m) :
    (∑ p ∈ (patternDilation m P i).primeFactors, ((M : ℝ) / p + 1)) ≤
      (M : ℝ) * (Real.log 8 / Real.log (P : ℝ)) + 3 * P := by
  have hi := labelDigit_toNat_lt hP' i
  have hcard : ((patternDilation m P i).primeFactors.card : ℝ) ≤ 3 * (P : ℝ) := by
    exact_mod_cast card_primeFactors_dilation_le hP hi
  have hrec := sum_reciprocal_primeFactors_dilation_le hP hi
  calc
    _ = (M : ℝ) * (∑ p ∈ (patternDilation m P i).primeFactors, (1 : ℝ) / p) +
        (patternDilation m P i).primeFactors.card := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_one_div]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hrec (by positivity)) hcard

/-- Under rationality, a suitable progression has average phase close to one. -/
theorem norm_patternAverage_sub_one_le {m P x M q : ℕ}
    (htail : ∀ n : ℕ, ∃ z : ℤ, (q : ℝ) * binaryTail (fun k ↦ (ω k : ℤ)) n = z)
    (hP : 1 < P) (hP' : 49 ^ m ≤ P) (hM : 0 < M)
    (hx : ∀ i, patternResidue m P i < x)
    (hxdiv : ∀ i, patternDilation m P i ∣ x - patternResidue m P i) :
    ‖patternAverage m P x M q - 1‖ ≤ patternCorrectionBound m P M q := by
  let a := patternDilation m P
  let r := patternResidue m P
  let Q := patternModulus m P
  let b (i : PatternLabel m) := (x - r i) / a i
  let d (i : PatternLabel m) := Q / a i
  have hQ (i : PatternLabel m) : a i ∣ Q := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  have hb (i : PatternLabel m) : 0 < b i :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (hx i)) (hxdiv i)) (patternDilation_pos m P i)
  have hd (i : PatternLabel m) : (a i).Coprime (d i) :=
    (coprime_prod_div a (patternDilation_pos m P) (patternDilation_pairwise_coprime hP') i).symm
  have hprog (t : ℕ) (i : PatternLabel m) : (x + Q * t - r i) / a i = b i + d i * t :=
    progression_quotient (patternDilation_pos m P i) (hx i).le (hQ i)
  have hphase := norm_average_dilatedPhase_sub_one_le htail (labelSign m) a b d
    (fun i ↦ (abs_labelSign m i).le) (fun i ↦ (patternDilation_pos m P i).ne') hb hd hM
  unfold patternAverage
  change ‖(∑ t ∈ Finset.range M, binaryPhase ((q : ℝ) *
    signedDilatedTail (labelSign m) a (fun i ↦ (x + Q * t - r i) / a i))) / (M : ℂ) - 1‖ ≤ _
  simp_rw [hprog]
  apply hphase.trans
  have hsum :
      (∑ i, 2 * ∑ p ∈ (a i).primeFactors, ((M : ℝ) / p + 1)) ≤
        (36 : ℝ) ^ m * (2 * ((M : ℝ) * (Real.log 8 / Real.log (P : ℝ)) + 3 * P)) := by
    calc
      _ ≤ ∑ _i : PatternLabel m, 2 * ((M : ℝ) * (Real.log 8 / Real.log (P : ℝ)) + 3 * P) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (sum_pattern_primeFactors_bound (M := M) hP hP' i) (by norm_num)
      _ = _ := by simp [nsmul_eq_mul, card_patternLabel]
  calc
    _ ≤ (2 * Real.pi * q *
        ((36 : ℝ) ^ m * (2 * ((M : ℝ) * (Real.log 8 / Real.log (P : ℝ)) + 3 * P)))) / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by
      unfold patternCorrectionBound
      have hMR : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp
      ring

/-- Bounding the phase average away from one for every denominator proves the exact conjecture. -/
theorem irrational_omega_series_of_patternAverage
    (hsmall : ∀ q : ℕ, 0 < q → ∃ m P x M : ℕ,
      1 < P ∧ 49 ^ m ≤ P ∧ 0 < M ∧
      (∀ i, patternResidue m P i < x) ∧
      (∀ i, patternDilation m P i ∣ x - patternResidue m P i) ∧
      ‖patternAverage m P x M q‖ + patternCorrectionBound m P M q < 1) :
    type_of% @Erdos69.erdos_69 := by
  have hω : Irrational omegaSeries := by
    by_contra h
    have hs : Summable fun n : ℕ ↦ ((ω n : ℤ) : ℝ) / 2 ^ n := by
      simpa using ArithmeticFunction.summable_cardDistinctFactors_div_two_pow
    have h' : ¬ Irrational (∑' n : ℕ, ((ω n : ℤ) : ℝ) / 2 ^ n) := by
      simpa [omegaSeries] using h
    obtain ⟨q, hq, htail⟩ := exists_common_denominator _ hs h'
    obtain ⟨m, P, x, M, hP, hP', hM, hx, hdiv, hlt⟩ := hsmall q hq
    have hnear := norm_patternAverage_sub_one_le htail hP hP' hM hx hdiv
    have htriangle : (1 : ℝ) ≤ ‖patternAverage m P x M q‖ +
        ‖patternAverage m P x M q - 1‖ := by
      simpa only [norm_one] using norm_le_norm_add_norm_sub (patternAverage m P x M q) (1 : ℂ)
    linarith
  exact omegaSeries_eq_shifted ▸ hω

end ErdosSwarm.Erdos69
