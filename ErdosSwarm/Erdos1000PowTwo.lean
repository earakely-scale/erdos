import FormalConjectures.ErdosProblems.«1000»

/-!
# New fractions at power-of-two denominators in Erdős #1000

A fraction with denominator `2 ^ (k + 1)` and even numerator can be written with denominator
`2 ^ k`. A fraction with odd numerator is already in lowest terms.
-/

namespace ErdosSwarm.Erdos1000PowTwo

/-- At denominator `2 ^ (k + 1)`, the `2 ^ k` odd numerators give exactly the new fractions. -/
theorem phiSeq_two_pow (k : ℕ) : Erdos1000.phiSeq (fun k => 2 ^ k) (k + 1) = 2 ^ k := by
  have half : 2 ^ (k + 1) / 2 = 2 ^ k := by simp [pow_succ]
  have new_iff (m : ℕ) :
      (∀ j < k + 1, ¬ 2 ^ (k + 1) / Nat.gcd m (2 ^ (k + 1)) ∣ 2 ^ j) ↔ ¬ 2 ∣ m := by
    constructor
    · intro hnew heven
      have two_dvd_gcd := Nat.dvd_gcd heven (by simp [pow_succ] : 2 ∣ 2 ^ (k + 1))
      apply hnew k (Nat.lt_succ_self k)
      simpa only [half] using Nat.div_dvd_div_left (Nat.gcd_dvd_right m (2 ^ (k + 1))) two_dvd_gcd
    · intro hodd j hj
      have coprime_two := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
      rw [(coprime_two.pow_right (k + 1)).gcd_eq_one, Nat.div_one,
        Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt]
      exact Nat.not_le.mpr hj
  simp only [Erdos1000.phiSeq, new_iff]
  have evens : ((Finset.Icc 1 (2 ^ (k + 1))).filter fun m => 2 ∣ m).card = 2 ^ k := by
    change ((Finset.Ioc 0 (2 ^ (k + 1))).filter fun m => 2 ∣ m).card = 2 ^ k
    rw [Nat.Ioc_filter_dvd_card_eq_div, half]
  have total := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 (2 ^ (k + 1))) (fun m => 2 ∣ m)
  rw [evens, Nat.card_Icc, Nat.add_sub_cancel] at total
  exact Nat.add_left_cancel (total.trans (by rw [pow_succ, Nat.mul_two]))

end ErdosSwarm.Erdos1000PowTwo
