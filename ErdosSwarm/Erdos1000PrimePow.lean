import FormalConjectures.ErdosProblems.«1000»

/-!
# New fractions at prime-power denominators in Erdős #1000

A numerator divisible by `p` already gives a fraction with denominator `p ^ k`.
Every other numerator is coprime to `p ^ (k + 1)`, so Euler's totient counts the new fractions.
-/

namespace ErdosSwarm.Erdos1000PrimePow

/-- For the sequence of powers of a prime, denominator `p ^ (k + 1)` contributes
exactly `(p - 1) * p ^ k` new fractions. -/
theorem phiSeq_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Erdos1000.phiSeq (fun k => p ^ k) (k + 1) = (p - 1) * p ^ k := by
  suffices Erdos1000.phiSeq (fun k => p ^ k) (k + 1) = (p ^ (k + 1)).totient by
    rw [this, Nat.totient_prime_pow_succ hp, Nat.mul_comm]
  unfold Erdos1000.phiSeq
  rw [← Nat.filter_coprime_Ico_eq_totient (p ^ (k + 1)) 1, Nat.add_comm 1 (p ^ (k + 1)),
    Finset.Ico_add_one_right_eq_Icc]
  apply congrArg Finset.card
  refine Finset.filter_congr fun m _ => ?_
  constructor
  · intro hnew
    rw [Nat.coprime_pow_left_iff (Nat.succ_pos k), hp.coprime_iff_not_dvd]
    intro hpm
    have hgcd := Nat.dvd_gcd hpm (dvd_pow_self p (Nat.succ_ne_zero k))
    have hdiv : p ^ (k + 1) / p = p ^ k := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    apply hnew k (Nat.lt_succ_self k)
    simpa only [hdiv] using Nat.div_dvd_div_left (Nat.gcd_dvd_right m (p ^ (k + 1))) hgcd
  · intro hcop j hj
    rw [hcop.symm.gcd_eq_one, Nat.div_one, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    exact Nat.not_le.mpr hj

end ErdosSwarm.Erdos1000PrimePow
