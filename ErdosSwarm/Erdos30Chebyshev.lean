import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev

/-!
# Chebyshev's factorial ratio for Erdős Problem 30

The logarithm of `(30n)! n! / ((15n)! (10n)! (6n)!)` counts the von Mangoldt
weight of a subset of the integers up to `30n`. This subset includes every
integer in `(5n, 30n]`. The bounds give a finite input to the prime-power
interval argument for the Sidon lower bound.
-/

namespace ErdosSwarm.Erdos30

open Finset ArithmeticFunction

/-- The logarithm of Chebyshev's factorial ratio at the scale `30n`. -/
noncomputable def chebyshevLogRatio (n : ℕ) : ℝ :=
  Real.log ((30 * n).factorial : ℝ) + Real.log (n.factorial : ℝ) -
    Real.log ((15 * n).factorial : ℝ) - Real.log ((10 * n).factorial : ℝ) -
    Real.log ((6 * n).factorial : ℝ)

/-- Expand a log factorial on any common summation interval ending at or above `m`. -/
private theorem log_factorial_eq_sum {m M : ℕ} (hm : m ≤ M) :
    Real.log (m.factorial : ℝ) = ∑ d ∈ Ioc 0 M, Λ d * (↑(m / d) : ℝ) := by
  calc
    Real.log (m.factorial : ℝ) = ∑ i ∈ Ioc 0 m, Real.log (i : ℝ) := by
      rw [← Real.log_prod (fun i hi => Nat.cast_ne_zero.mpr (mem_Ioc.mp hi).1.ne'),
        ← Nat.cast_prod, ← Ico_add_one_add_one_eq_Ioc, zero_add, prod_Ico_id_eq_factorial]
    _ = ∑ d ∈ Ioc 0 m, Λ d * (↑(m / d) : ℝ) := by
      simpa only [vonMangoldt_mul_zeta, log_apply] using sum_Ioc_mul_zeta_eq_sum Λ m
    _ = ∑ d ∈ Ioc 0 M, Λ d * (↑(m / d) : ℝ) := by
      refine sum_subset (Ioc_subset_Ioc_right hm) fun d hd hdm => ?_
      have hlt : m < d := by
        exact lt_of_not_ge fun h => hdm (mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1, h⟩)
      simp [Nat.div_eq_of_lt hlt]

/-- The coefficient of `Λ d` when `k = 30n / d` is an integer quotient. -/
private def weight (k : ℕ) : ℤ :=
  (k : ℤ) + ↑(k / 30) - ↑(k / 2) - ↑(k / 3) - ↑(k / 5)

private theorem weight_bounds (k : ℕ) : 0 ≤ weight k ∧ weight k ≤ 1 := by
  have periodic (r q : ℕ) : weight (r + 30 * q) = weight r := by
    unfold weight
    omega
  have reduce := periodic (k % 30) (k / 30)
  rw [Nat.mod_add_div] at reduce
  rw [reduce]
  exact (show ∀ r : Fin 30, 0 ≤ weight r.val ∧ weight r.val ≤ 1 by decide)
    ⟨k % 30, Nat.mod_lt _ (by decide)⟩

private theorem weight_eq_one {k : ℕ} (hpos : 0 < k) (hlt : k < 6) : weight k = 1 :=
  (show ∀ r : Fin 6, 0 < r.val → weight r.val = 1 by decide) ⟨k, hlt⟩ hpos

private theorem chebyshevLogRatio_eq_sum (n : ℕ) :
    chebyshevLogRatio n = ∑ d ∈ Ioc 0 (30 * n), Λ d * (weight (30 * n / d) : ℝ) := by
  unfold chebyshevLogRatio
  rw [log_factorial_eq_sum (le_refl (30 * n)),
    log_factorial_eq_sum (show n ≤ 30 * n by omega),
    log_factorial_eq_sum (show 15 * n ≤ 30 * n by omega),
    log_factorial_eq_sum (show 10 * n ≤ 30 * n by omega),
    log_factorial_eq_sum (show 6 * n ≤ 30 * n by omega),
    ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Nat.div_right_comm (30 * n) d, show 30 * n / 30 = n by omega,
    show 30 * n / 2 = 15 * n by omega, show 30 * n / 3 = 10 * n by omega,
    show 30 * n / 5 = 6 * n by omega]
  ring

/-- All von Mangoldt weight in `(5n, 30n]` occurs in the log factorial ratio. -/
theorem psi_sub_le_chebyshevLogRatio (n : ℕ) :
    Chebyshev.psi (30 * (n : ℝ)) - Chebyshev.psi (5 * (n : ℝ)) ≤ chebyshevLogRatio n := by
  have hle : 5 * n ≤ 30 * n := by omega
  calc
    _ = ∑ d ∈ Ioc (5 * n) (30 * n), Λ d := by
      norm_cast
      simp only [Chebyshev.psi, Nat.floor_natCast]
      rw [← sum_Ioc_consecutive (fun d => Λ d) (Nat.zero_le _) hle, add_sub_cancel_left]
    _ = ∑ d ∈ Ioc (5 * n) (30 * n), Λ d * (weight (30 * n / d) : ℝ) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨hsmall, hlarge⟩ := mem_Ioc.mp hd
      have hdpos : 0 < d := by omega
      have hpos := Nat.div_pos hlarge hdpos
      have hlt : 30 * n / d < 6 := (Nat.div_lt_iff_lt_mul hdpos).mpr (by omega)
      simp [weight_eq_one hpos hlt]
    _ ≤ ∑ d ∈ Ioc 0 (30 * n), Λ d * (weight (30 * n / d) : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_left (Nat.zero_le _)) fun d _ _ => ?_
      exact mul_nonneg vonMangoldt_nonneg (by exact_mod_cast (weight_bounds (30 * n / d)).1)
    _ = _ := (chebyshevLogRatio_eq_sum n).symm

/-- Each von Mangoldt weight up to `30n` occurs at most once in the log factorial ratio. -/
theorem chebyshevLogRatio_le_psi (n : ℕ) :
    chebyshevLogRatio n ≤ Chebyshev.psi (30 * (n : ℝ)) := by
  norm_cast
  rw [chebyshevLogRatio_eq_sum, Chebyshev.psi, Nat.floor_natCast]
  refine sum_le_sum fun d _ => ?_
  have h : (weight (30 * n / d) : ℝ) ≤ 1 := by exact_mod_cast (weight_bounds _).2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (vonMangoldt_nonneg (n := d))

/-- The logarithm of Chebyshev's factorial ratio is nonnegative at every scale. -/
theorem chebyshevLogRatio_nonneg (n : ℕ) : 0 ≤ chebyshevLogRatio n := by
  have h : 5 * (n : ℝ) ≤ 30 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
  exact (sub_nonneg.mpr (Chebyshev.psi_mono h)).trans (psi_sub_le_chebyshevLogRatio n)

/-- At zero, all five factorials in Chebyshev's ratio equal one. -/
@[simp] theorem chebyshevLogRatio_zero : chebyshevLogRatio 0 = 0 := by
  simp [chebyshevLogRatio]

end ErdosSwarm.Erdos30
