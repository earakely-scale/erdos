import ErdosSwarm.Erdos30FactorialWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two factorial rows for the 457/500 interval

The table reproduces the two columns in the
[coefficient file](../experiments/erdos30/factorial-interval/coefficients.csv).
For each column, the weighted sum at 27720 is zero. Factoring each scale into primes reduces the strict slope comparison
to four integer power bounds for the logarithms of 3, 5, 7 and 11 relative to log 2.
-/

namespace ErdosSwarm.Erdos30.FactorialInterval

/-- Divisors of 27720 with their coefficients in rows A and B of the interval certificate. -/
def rows : List (ℕ × ℤ × ℤ) :=
  [(1, 15, 58), (2, -15, -58), (3, -15, -58), (4, 0, 0),
   (5, -15, -58), (6, 15, 58), (7, -15, -58), (8, 0, 0),
   (9, 0, 0), (10, 15, 58), (11, -15, -58), (12, -15, 0),
   (14, 15, 0), (15, 0, 58), (18, -15, -58), (20, 0, -58),
   (21, 15, 58), (22, 0, 58), (24, 15, -58), (28, -15, 58),
   (30, -15, -116), (33, 15, 0), (35, 15, 58), (36, 15, 58),
   (40, -15, 0), (42, -30, -58), (44, 15, -58), (45, -15, 0),
   (55, 25, 58), (56, 5, 0), (60, 15, 58), (63, -10, -58),
   (66, -5, 0), (70, -30, -58), (72, -15, 0), (77, 15, 0),
   (84, 45, -58), (88, -15, 58), (90, 30, 58), (99, -30, 116),
   (105, -15, -174), (110, -15, -174), (120, 10, 58), (126, 15, 174),
   (132, 5, -58), (140, 30, 0), (154, 0, 58), (165, -25, -58),
   (168, -35, 58), (180, -35, -116), (198, 50, -174), (210, 75, 290),
   (220, -25, 232), (231, -30, -116), (252, -20, -216), (264, -25, 100),
   (280, -20, 26), (308, 30, -142), (315, 25, 58), (330, 35, 232),
   (360, 30, -58), (385, -31, -121), (396, -29, 63), (420, -90, -58),
   (440, 35, -116), (462, 20, 106), (495, 35, 116), (504, 40, 100),
   (616, -50, -32), (630, -60, -232), (660, 5, -74), (693, 55, 174),
   (770, 21, 121), (792, 24, -47), (840, 45, -84), (924, -27, 36),
   (990, -123, -174), (1155, 91, 48), (1260, 48, 274), (1320, -10, -116),
   (1386, -44, -100), (1540, -45, -106), (1848, 63, 48), (1980, 82, -10),
   (2310, -101, -328), (2520, -33, 74), (2772, 1, 103), (3080, 50, 77),
   (3465, -68, -159), (3960, 17, -11), (4620, 77, 160), (5544, -31, -120),
   (6930, 151, 199), (9240, -13, -57), (13860, 2, -554), (27720, 86, -278)]

/-- Row A supplies the lower bound for the Chebyshev slope. -/
def lowerRow (d : ℕ) : ℤ := ((rows.lookup d).getD (0, 0)).1

/-- Row B supplies the upper bound for the Chebyshev slope. -/
def upperRow (d : ℕ) : ℤ := ((rows.lookup d).getD (0, 0)).2

/-- Factoring 27720 as 8 · 9 · 5 · 7 · 11 gives exactly the divisors in the table. -/
theorem divisors_eq_keys : (27720 : ℕ).divisors = (rows.map Prod.fst).toFinset := by
  rw [show (27720 : ℕ) = 8 * 9 * 5 * 7 * 11 by decide]
  simp only [Nat.divisors_mul]
  decide +kernel

/-- Both coefficients vanish away from the divisors of the period. -/
theorem rows_zero_of_not_dvd {d : ℕ} (hd : ¬d ∣ 27720) :
    lowerRow d = 0 ∧ upperRow d = 0 := by
  have hlookup : rows.lookup d = none := by
    refine List.lookup_eq_none_iff.mpr fun row hrow => ?_
    simp only [bne_iff_ne]
    intro heq
    apply hd
    apply Nat.dvd_of_mem_divisors
    rw [divisors_eq_keys]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨row, hrow, heq.symm⟩)
  simp [lowerRow, upperRow, hlookup]

/-- Row A satisfies the balance hypothesis for the periodic divisor weight. -/
theorem lowerRow_balance : factorialWeight 27720 lowerRow 27720 = 0 := by
  rw [factorialWeight, divisors_eq_keys]
  decide +kernel

/-- Row B satisfies the balance hypothesis for the periodic divisor weight. -/
theorem upperRow_balance : factorialWeight 27720 upperRow 27720 = 0 := by
  rw [factorialWeight, divisors_eq_keys]
  decide +kernel

/-- The Stirling limit for a balanced row at scale 27720. -/
noncomputable def logSlope (c : ℕ → ℤ) : ℝ :=
  ∑ d ∈ (27720 : ℕ).divisors, (c d : ℝ) * (27720 / d : ℕ) * Real.log (27720 / d : ℕ)

private def primes : Finset ℕ := {2, 3, 5, 7, 11}

/-- The largest prime exponent in 27720 is three. Count the powers through the cube
that divide a given scale. Their product is verified in `factor_scales`. -/
private def exponent (n p : ℕ) : ℕ :=
  ((Finset.Icc 1 3).filter fun j => p ^ j ∣ n).card

private theorem factor_scales : ∀ d ∈ (27720 : ℕ).divisors,
    ∏ p ∈ primes, p ^ exponent (27720 / d) p = 27720 / d := by
  rw [divisors_eq_keys]
  decide +kernel

private def logCoefficient (c : ℕ → ℤ) (p : ℕ) : ℤ :=
  ∑ d ∈ (27720 : ℕ).divisors,
    c d * (↑(27720 / d) : ℤ) * (↑(exponent (27720 / d) p) : ℤ)

private theorem logSlope_eq_sum (c : ℕ → ℤ) :
    logSlope c = ∑ p ∈ primes, (logCoefficient c p : ℝ) * Real.log p := by
  have hlog (d : ℕ) (hd : d ∈ (27720 : ℕ).divisors) :
      Real.log (27720 / d : ℕ) = ∑ p ∈ primes, (exponent (27720 / d) p : ℝ) * Real.log p := by
    calc Real.log (27720 / d : ℕ) =
          Real.log (∏ p ∈ primes, (p : ℝ) ^ exponent (27720 / d) p) := by
            exact congrArg Real.log (by exact_mod_cast (factor_scales d hd).symm)
      _ = _ := by
        rw [Real.log_prod (fun p hp => pow_ne_zero _ (by
          simp [primes] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num))]
        simp only [Real.log_pow]
  unfold logSlope
  calc _ = ∑ d ∈ (27720 : ℕ).divisors, ∑ p ∈ primes,
          (c d : ℝ) * (27720 / d : ℕ) * (exponent (27720 / d) p : ℝ) * Real.log p := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [hlog d hd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [logCoefficient, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.sum_mul]

private theorem logSlope_eq_of_coefficients (c : ℕ → ℤ) (e₂ e₃ e₅ e₇ e₁₁ : ℕ)
    (h : [logCoefficient c 2, logCoefficient c 3, logCoefficient c 5,
            logCoefficient c 7, logCoefficient c 11] =
         [(e₂ : ℤ), e₃, e₅, e₇, e₁₁]) :
    logSlope c = e₂ * Real.log 2 + e₃ * Real.log 3 + e₅ * Real.log 5 +
      e₇ * Real.log 7 + e₁₁ * Real.log 11 := by
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h₂, h₃, h₅, h₇, h₁₁⟩ := h
  rw [logSlope_eq_sum]
  simp [primes, h₂, h₃, h₅, h₇, h₁₁, add_assoc]

/-- The coefficients of the five prime logarithms in the lower row's Stirling limit. -/
theorem logSlope_lowerRow :
    logSlope lowerRow = 148642 * Real.log 2 + 119358 * Real.log 3 + 47870 * Real.log 5 +
      23933 * Real.log 7 + 15873 * Real.log 11 := by
  simpa only [Nat.cast_ofNat] using logSlope_eq_of_coefficients lowerRow
    148642 119358 47870 23933 15873 (by
      unfold logCoefficient
      rw [divisors_eq_keys]
      decide +kernel)

/-- The coefficients of the five prime logarithms in the upper row's Stirling limit. -/
theorem logSlope_upperRow :
    logSlope upperRow = 673864 * Real.log 2 + 359673 * Real.log 3 + 188925 * Real.log 5 +
      149604 * Real.log 7 + 82808 * Real.log 11 := by
  simpa only [Nat.cast_ofNat] using logSlope_eq_of_coefficients upperRow
    673864 359673 188925 149604 82808 (by
      unfold logCoefficient
      rw [divisors_eq_keys]
      decide +kernel)

private theorem log_product_bound {p q a b : ℕ} (hp : 0 < p) (h : p ^ a ≤ q ^ b) :
    (a : ℝ) * Real.log p ≤ (b : ℝ) * Real.log q := by
  have hreal : (p : ℝ) ^ a ≤ (q : ℝ) ^ b := by exact_mod_cast h
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos (Nat.cast_pos.mpr hp) a) hreal

set_option exponentiation.threshold 113359 in
/-- After clearing the slope denominators, the lower row exceeds 457/500 times the upper row.
The power bounds enclose each needed logarithm in units of `log 2 / 32768`. -/
theorem slope_margin :
    457 * 15 * 90 * logSlope upperRow < 500 * 58 * 89 * logSlope lowerRow := by
  rw [logSlope_lowerRow, logSlope_upperRow]
  have h₃ := log_product_bound (p := 2) (q := 3) (a := 51936) (b := 32768)
    (by decide) (by decide)
  have h₅ := log_product_bound (p := 2) (q := 5) (a := 76084) (b := 32768)
    (by decide) (by decide)
  have h₇ := log_product_bound (p := 7) (q := 2) (a := 32768) (b := 91992)
    (by decide) (by decide)
  have h₁₁ := log_product_bound (p := 11) (q := 2) (a := 32768) (b := 113359)
    (by decide) (by decide)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  push_cast at h₃ h₅ h₇ h₁₁
  linarith only [h₂, h₃, h₅, h₇, h₁₁]

end ErdosSwarm.Erdos30.FactorialInterval
