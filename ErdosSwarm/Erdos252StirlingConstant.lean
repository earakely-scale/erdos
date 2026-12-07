import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand

/-!
# A nonintegral constant in the factorial tails of Erdős #252

Expanding `(n+j)^k` in falling factorials and dividing by `(n+j).descFactorial j`
leaves `Nat.stirlingSecond k j` at index `j`. In the weighted sum of these
coefficients, a prime `q` with `k/2 < q ≤ k` divides just one denominator.
-/

namespace ErdosSwarm.Erdos252

open scoped Nat ArithmeticFunction.sigma
open Finset

/-- Expand a power in falling factorials with Stirling numbers of the second kind. -/
theorem pow_eq_sum_stirlingSecond_mul_descFactorial (x k : ℕ) :
    x ^ k = ∑ i ∈ range (k + 1), k.stirlingSecond i * x.descFactorial i := by
  have hmul (i : ℕ) :
      x * x.descFactorial i = i * x.descFactorial i + x.descFactorial (i + 1) := by
    rw [Nat.descFactorial_succ, ← Nat.add_mul]
    by_cases hi : i ≤ x
    · rw [Nat.add_sub_of_le hi]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  induction k with
  | zero => simp [Nat.stirlingSecond]
  | succ k ih =>
    let g (i : ℕ) := (i * k.stirlingSecond i) * x.descFactorial i
    have hshift : ∑ i ∈ range (k + 1), g i = ∑ i ∈ range (k + 1), g (i + 1) := by
      simpa [g, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self k)] using
        (sum_range_succ g (k + 1)).symm.trans (sum_range_succ' g (k + 1))
    calc
      x ^ (k + 1) = ∑ i ∈ range (k + 1),
          (g i + k.stirlingSecond i * x.descFactorial (i + 1)) := by
        rw [pow_succ, ih, sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_assoc, Nat.mul_comm (x.descFactorial i), hmul]
        dsimp [g]
        ring
      _ = ∑ i ∈ range (k + 1), (k + 1).stirlingSecond (i + 1) *
          x.descFactorial (i + 1) := by
        rw [sum_add_distrib, hshift, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [Nat.stirlingSecond_succ_succ, add_mul]
      _ = _ := by rw [sum_range_succ' _ (k + 1)]; simp

private theorem stirlingSecond_pos {k j : ℕ} (hj : 0 < j) (hjk : j ≤ k) :
    0 < k.stirlingSecond j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    by_cases h : j = k + 1
    · rw [h, Nat.stirlingSecond_self]
      decide
    rw [Nat.stirlingSecond_succ_left k j hj.ne']
    exact Nat.add_pos_left (Nat.mul_pos hj (ih hj (by omega))) _

private theorem stirlingSecond_lt_pow {k q : ℕ} (hq : 2 ≤ q) (hqk : q ≤ k) :
    k.stirlingSecond q < q ^ k := by
  -- At x = q the term with index q contributes S(k,q) times q! to the expansion.
  have hsum := single_le_sum (f := fun i => k.stirlingSecond i * q.descFactorial i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (show q < k + 1 by omega))
  rw [← pow_eq_sum_stirlingSecond_mul_descFactorial, Nat.descFactorial_self] at hsum
  have hfac : 2 ≤ q ! := Nat.factorial_le hq
  have hpos := stirlingSecond_pos (show 0 < q by omega) hqk
  nlinarith

/-- The rational constant contributed by the Stirling expansion of the finite prefix. -/
def sigmaStirlingConstant (k : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 k, (σ k j : ℚ) * k.stirlingSecond j / (j : ℚ) ^ k

/-- The term at a Bertrand prime prevents the Stirling constant from being an integer. -/
theorem sigmaStirlingConstant_ne_int {k : ℕ} (hk : 2 ≤ k) (z : ℤ) :
    sigmaStirlingConstant k ≠ (z : ℚ) := by
  obtain ⟨q, hq, hhalf, htwice⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hqk : q ≤ k := by omega
  have hqmem : q ∈ Icc 1 k := mem_Icc.mpr ⟨hq.pos, hqk⟩
  let rest := (Icc 1 k).erase q
  let D := ∏ j ∈ rest, j ^ k
  let a (j : ℕ) := σ k j * k.stirlingSecond j
  let f (j : ℕ) := (a j : ℚ) / (j : ℚ) ^ k
  have hcop : (q ^ k).Coprime D := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro j hj
    obtain ⟨hne, hjmem⟩ := mem_erase.mp hj
    obtain ⟨hjpos, hjk⟩ := mem_Icc.mp hjmem
    apply Nat.Coprime.pow_right
    exact hq.coprime_iff_not_dvd.mpr fun h =>
      hne (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega))
  -- Every summand away from q becomes an integer after multiplication by D.
  let u := ∑ j ∈ rest, D / j ^ k * a j
  have hu : (D : ℚ) * ∑ j ∈ rest, f j = (u : ℚ) := by
    rw [mul_sum]
    dsimp only [u]
    push_cast
    apply sum_congr rfl
    intro j hj
    have hd : j ^ k ∣ D := dvd_prod_of_mem (fun j => j ^ k) hj
    have hjpos := (mem_Icc.mp (mem_erase.mp hj).2).1
    have hj0 : ((j ^ k : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_div hd hj0, Nat.cast_pow]
    dsimp only [f]
    ring
  intro heq
  have hsum : ∑ j ∈ rest, f j + f q = (z : ℚ) := by
    rw [show rest = (Icc 1 k).erase q from rfl, sum_erase_add _ _ hqmem]
    simpa only [f, a, Nat.cast_mul, sigmaStirlingConstant] using heq
  have hclear := congrArg (fun s : ℚ => (D : ℚ) * s) hsum
  rw [mul_add, hu] at hclear
  have hfrac : (a q : ℚ) * D / (q : ℚ) ^ k = ((D : ℤ) * z - u : ℤ) := by
    push_cast
    calc
      _ = (D : ℚ) * f q := by dsimp only [f]; ring
      _ = _ := by linarith only [hclear]
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hint : (a q : ℤ) * D = ((D : ℤ) * z - u) * (q : ℤ) ^ k := by
    exact_mod_cast (div_eq_iff (pow_ne_zero k hq0)).mp hfrac
  have hdvd : q ^ k ∣ a q * D := by
    apply Int.natCast_dvd_natCast.mp
    push_cast
    exact ⟨(D : ℤ) * z - u, hint.trans (mul_comm _ _)⟩
  have hσ : σ k q = q ^ k + 1 := by
    rw [ArithmeticFunction.sigma_apply, hq.divisors, sum_pair hq.one_lt.ne]
    simp [add_comm]
  have hcopσ : (q ^ k).Coprime (σ k q) := by
    rw [hσ, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hdvs : q ^ k ∣ k.stirlingSecond q :=
    hcopσ.dvd_mul_left.mp (hcop.dvd_mul_right.mp hdvd)
  exact (stirlingSecond_lt_pow hq.two_le hqk).not_ge
    (Nat.le_of_dvd (stirlingSecond_pos hq.pos hqk) hdvs)

end ErdosSwarm.Erdos252
