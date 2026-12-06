import ErdosSwarm.Erdos955UntouchableCertificate

/-!
# A lower density of at least three fiftieths for untouchable numbers

We apply the finite gcd-class certificate to a modulus with 172,032 divisors.
Fixing the exponents of 2, 3 and 5 splits the rounded numerator into 84 sums.
Each sum over the eleven remaining primes is checked by the kernel.

The pinned Formal Conjectures statement for Erdős #418 credits Yong-Gao Chen
and Qing-Qing Zhao, *Nonaliquot numbers* (2011), with the bound 0.06.
-/

namespace ErdosSwarm.Erdos955

open Finset

namespace UntouchableCertificate

/-- Prime-power factorization of the modulus 18,839,176,317,604,843,200. -/
def factorsThrough43 : List (ℕ × ℕ) :=
  [(2, 6), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1),
   (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1), (43, 1)]

-- Row i fixes the exponent of 2. Within it, column 3*j+k fixes the exponents
-- j of 3 and k of 5. Every entry accounts for all 2^11 tail choices.
private def subtotals : List (List ℕ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [7036, 425054, 187224, 3343827, 2960901, 818191, 3016162, 1228377, 328686,
    1768666, 647988, 172137],
   [485043, 2090319, 685687, 6680872, 2126174, 559320, 2871196, 795618, 206683,
    1525707, 410066, 106158],
   [1074634, 1701492, 493587, 4183912, 1176760, 306207, 1670241, 430143, 110883,
    873862, 220390, 56639],
   [861706, 987494, 278263, 2270048, 612686, 158730, 884972, 221961, 57011,
    460533, 113443, 29041],
   [529182, 525057, 146288, 1176062, 311897, 80612, 453944, 112510, 28815,
    235650, 57415, 14651],
   [578597, 540169, 149794, 1195906, 314647, 81253, 459538, 113303, 29009,
    238310, 57798, 14740]]

private def subtotal (i j k : ℕ) : ℕ := (subtotals.getD i []).getD (3 * j + k) 0

set_option maxHeartbeats 5000000 in
private theorem numerator_eq_subtotals : numerator (10 ^ 9) factorsThrough43 =
    ∑ i ∈ range 7, ∑ j ∈ range 4, ∑ k ∈ range 3, subtotal i j k := by
  rewrite [numerator, factorsThrough43, sumRows]
  apply sum_congr rfl
  intro i hi
  rewrite [sumRows]
  apply sum_congr rfl
  intro j hj
  rewrite [sumRows]
  apply sum_congr rfl
  intro k hk
  simp only [mem_range] at hi hj hk
  interval_cases i <;> interval_cases j <;> interval_cases k <;> decide +kernel

/-- The full rounded gcd-class numerator at scale one billion. -/
theorem numerator_factorsThrough43 : numerator (10 ^ 9) factorsThrough43 = 60126877 := by
  rw [numerator_eq_subtotals]
  decide +kernel

end UntouchableCertificate

open UntouchableCertificate

/-- The lower natural density of untouchable numbers is at least 3/50. -/
theorem three_div_50_le_lowerDensity_untouchable :
    (3 / 50 : ℝ) ≤ {n : ℕ | n.IsUntouchable}.lowerDensity := by
  have h := le_lowerDensity (Q := 10 ^ 9) (by decide) factorsThrough43
    (by decide +kernel) (by decide +kernel)
  rw [numerator_factorsThrough43] at h
  exact le_trans (by norm_num : (3 / 50 : ℝ) ≤ (60126877 : ℕ) / ((10 ^ 9 : ℕ) : ℝ)) h

end ErdosSwarm.Erdos955
