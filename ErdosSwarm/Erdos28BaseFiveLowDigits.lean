import ErdosSwarm.Erdos28BaseFiveCountRange
import ErdosSwarm.Erdos28BaseFiveIntervalCounts

/-!
# The low-digit rules for digits 0 and 1 in the base-five family `{0, 1, 3}`

Write `R n = sumRep (digitFamily 5 {0, 1, 3}) n`. The digit sums of `{0, 1, 3}` are
`0, 1, 2, 3, 4, 6`, each counted with order. A low digit 0 of the target comes only
from `0 + 0`, since `5` is not a digit sum, so `R (5 m) = R m`. A low digit 1 comes
from `0 + 1` and `1 + 0` without a carry and from `3 + 3 = 6` with one, so
`R (5 m + 6) = 2 R (m + 1) + R m`. With the rules for the digits 2, 3 and 4
(`sumRep_baseFive_two_add_five_mul`, `sumRep_baseFive_three_four_eq_two_mul`) this gives
a full recursion for `R`. At the base-five repunits `(5 ^ k - 1) / 4 = 11…1₅` the counts
follow the Pell recurrence `1, 2, 5, 12, 29, …`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- A low digit 0 keeps the representation count: `5` is not a sum of two digits. -/
theorem sumRep_baseFive_five_mul (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (5 * m) = sumRep (digitFamily 5 {0, 1, 3}) m := by
  have h := sumRep_digitFamily_add_mul_eq_carry (q := 5) (D := {0, 1, 3}) (by decide)
    (by decide) (by decide) (r := 0) (by decide) m
  rw [zero_add, ← cnt_eq_sumRep, ← cnt_eq_sumRep] at h
  have h0 : cnt {0, 1, 3} 0 = 1 := by decide
  have h5 : cnt {0, 1, 3} (5 + 0) = 0 := by decide
  rw [h, h0, h5]
  simp only [one_mul, zero_mul, ite_self, add_zero]

/-- A low digit 1 with a carry-capable high part: `1 = 0 + 1 = 1 + 0` and `6 = 3 + 3`. -/
theorem sumRep_baseFive_five_mul_add_six (m : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (5 * m + 6) =
      2 * sumRep (digitFamily 5 {0, 1, 3}) (m + 1) + sumRep (digitFamily 5 {0, 1, 3}) m := by
  have h := sumRep_digitFamily_add_mul_eq_carry (q := 5) (D := {0, 1, 3}) (by decide)
    (by decide) (by decide) (r := 1) (by decide) (m + 1)
  rw [← cnt_eq_sumRep, ← cnt_eq_sumRep] at h
  have h1 : cnt {0, 1, 3} 1 = 2 := by decide
  have h6 : cnt {0, 1, 3} (5 + 1) = 1 := by decide
  have hn : 5 * m + 6 = 1 + 5 * (m + 1) := by ring
  rw [hn, h, h1, h6]
  simp

/-- The base-five repunits `(5 ^ k - 1) / 4 = 11…1₅` have Pell representation counts. -/
theorem sumRep_baseFive_repunit_succ_succ (k : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) ((5 ^ (k + 2) - 1) / 4) =
      2 * sumRep (digitFamily 5 {0, 1, 3}) ((5 ^ (k + 1) - 1) / 4) +
        sumRep (digitFamily 5 {0, 1, 3}) ((5 ^ k - 1) / 4) := by
  have hmod : 5 ^ k % 4 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h1 : 5 ^ (k + 1) = 5 * 5 ^ k := pow_succ' 5 k
  have h2 : 5 ^ (k + 2) = 25 * 5 ^ k := by rw [pow_add]; ring
  have e2 : (5 ^ (k + 2) - 1) / 4 = 5 * (5 * ((5 ^ k - 1) / 4)) + 6 := by omega
  have e1 : (5 ^ (k + 1) - 1) / 4 = 5 * ((5 ^ k - 1) / 4) + 1 := by omega
  rw [e2, sumRep_baseFive_five_mul_add_six, e1, sumRep_baseFive_five_mul]

end ErdosSwarm.Erdos28Windows
