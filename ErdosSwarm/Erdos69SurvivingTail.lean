import ErdosSwarm.Erdos69Construction
import ErdosSwarm.Erdos69RationalPhase

/-!
# The tail after signed cancellation

The zeroth coefficient is an integer and has no effect on the phase. The
subsequent `6m` terms cancel, leaving a tail with small dyadic weights.
-/

namespace ErdosSwarm.Erdos69

open scoped ArithmeticFunction.omega

private theorem binaryPhase_add_int (x : ℝ) (z : ℤ) : binaryPhase (x + z) = binaryPhase x := by
  simp only [binaryPhase, Complex.ofReal_add, Complex.ofReal_intCast, add_mul, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The signed prime-factor coefficient at direction `k` on the progression. -/
def signedOmegaCoefficient (m P y k : ℕ) : ℤ :=
  ∑ i : PatternLabel m, labelSign m i *
    (ω (patternDilation m P i *
      (k + (y - patternResidue m P i) / patternDilation m P i)) : ℤ)

/-- The phase is determined by the terms after the cancelled directions. -/
theorem binaryPhase_signedDilatedTail_eq_surviving {m P y q : ℕ}
    (hy : ∀ i, patternResidue m P i < y)
    (hdiv : ∀ i, patternDilation m P i ∣ y - patternResidue m P i) :
    binaryPhase ((q : ℝ) * signedDilatedTail (labelSign m) (patternDilation m P)
      (fun i ↦ (y - patternResidue m P i) / patternDilation m P i)) =
      binaryPhase ((q : ℝ) *
        ∑' k : ℕ, (signedOmegaCoefficient m P y (k + (6 * m + 1)) : ℝ) / 2 ^ (k + (6 * m + 1))) := by
  let a := patternDilation m P
  let n (i : PatternLabel m) := (y - patternResidue m P i) / a i
  let g (i : PatternLabel m) (k : ℕ) : ℝ :=
    (labelSign m i : ℝ) * ((ω (a i * (k + n i)) : ℝ) / 2 ^ k)
  let f (k : ℕ) : ℝ := (signedOmegaCoefficient m P y k : ℝ) / 2 ^ k
  have hn (i : PatternLabel m) : 0 < n i :=
    Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (hy i)) (hdiv i)) (patternDilation_pos m P i)
  have hs (i : PatternLabel m) : Summable (g i) :=
    (summable_weighted_omega_dilation (patternDilation_pos m P i).ne' (hn i).ne').mul_left _
  have hf_eq (k : ℕ) : f k = ∑ i, g i k := by
    simp only [f, g, signedOmegaCoefficient, Int.cast_sum, Int.cast_mul, Int.cast_natCast, a, n]
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
  have hf : Summable f := by
    change Summable (fun k ↦ f k)
    simp_rw [hf_eq]
    exact summable_sum fun i (_ : i ∈ (Finset.univ : Finset (PatternLabel m))) ↦ hs i
  have htsum : (∑' k, f k) = signedDilatedTail (labelSign m) a n := by
    simp_rw [hf_eq]
    rw [Summable.tsum_finsetSum (fun i _ ↦ hs i)]
    apply Finset.sum_congr rfl
    intro i _
    simp only [g, tsum_mul_left, binaryTail, Int.cast_natCast]
  have hfin : (∑ k ∈ Finset.range (6 * m + 1), f k) = signedOmegaCoefficient m P y 0 := by
    rw [Finset.sum_eq_single 0]
    · simp [f]
    · intro k hk hk0
      have hcancel := signed_dilated_omega_coefficient_eq_zero (m := m) (P := P) (x := y)
        (fun i ↦ (hy i).le) hdiv (Nat.pos_of_ne_zero hk0) (by simpa using Finset.mem_range.mp hk)
      have hz : (signedOmegaCoefficient m P y k : ℝ) = 0 := by
        simpa only [signedOmegaCoefficient, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hcancel
      simp [f, hz]
    · simp
  have hsplit := hf.sum_add_tsum_nat_add (6 * m + 1)
  rw [hfin, htsum] at hsplit
  change binaryPhase ((q : ℝ) * signedDilatedTail (labelSign m) a n) =
    binaryPhase ((q : ℝ) * ∑' k : ℕ, f (k + (6 * m + 1)))
  rw [← hsplit, mul_add, add_comm]
  have hcast : (q : ℝ) * (signedOmegaCoefficient m P y 0 : ℝ) =
      (((q : ℤ) * signedOmegaCoefficient m P y 0 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, binaryPhase_add_int]

end ErdosSwarm.Erdos69
