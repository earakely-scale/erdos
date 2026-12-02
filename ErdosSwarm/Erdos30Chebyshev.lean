import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Chebyshev

/-!
# Chebyshev's factorial ratio for Erdős Problem 30

The logarithm of `(30n)! n! / ((15n)! (10n)! (6n)!)` counts the von Mangoldt
weight of a subset of the integers up to `30n`. This subset includes every
integer in `(5n, 30n]`. At the scale `210n`, it also includes `(21n, 30n]`.
The bounds give a finite input to the prime-power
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
theorem log_factorial_eq_sum {m M : ℕ} (hm : m ≤ M) :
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

/-- The increment of Chebyshev's `ψ` between natural endpoints is the von Mangoldt sum on
the left-open interval. -/
theorem psi_sub_eq_sum_Ioc {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.psi (b : ℝ) - Chebyshev.psi (a : ℝ) = ∑ d ∈ Ioc a b, Λ d := by
  simp only [Chebyshev.psi, Nat.floor_natCast]
  rw [← sum_Ioc_consecutive (fun d => Λ d) (Nat.zero_le _) hab, add_sub_cancel_left]

private theorem sum_le_chebyshevLogRatio {n : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Ioc 0 (30 * n)) (hw : ∀ d ∈ s, weight (30 * n / d) = 1) :
    ∑ d ∈ s, Λ d ≤ chebyshevLogRatio n := by
  rw [chebyshevLogRatio_eq_sum]
  calc
    _ = ∑ d ∈ s, Λ d * (weight (30 * n / d) : ℝ) := by
      exact sum_congr rfl fun d hd => by simp [hw d hd]
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hs fun d _ _ => ?_
      exact mul_nonneg vonMangoldt_nonneg (by exact_mod_cast (weight_bounds (30 * n / d)).1)

private theorem weight_eq_one_of_mem_top {n d : ℕ} (hd : d ∈ Ioc (5 * n) (30 * n)) :
    weight (30 * n / d) = 1 := by
  obtain ⟨hsmall, hlarge⟩ := mem_Ioc.mp hd
  have hdpos : 0 < d := by omega
  exact weight_eq_one (Nat.div_pos hlarge hdpos) ((Nat.div_lt_iff_lt_mul hdpos).mpr (by omega))

/-- All von Mangoldt weight in `(5n, 30n]` occurs in the log factorial ratio. -/
theorem psi_sub_le_chebyshevLogRatio (n : ℕ) :
    Chebyshev.psi (30 * (n : ℝ)) - Chebyshev.psi (5 * (n : ℝ)) ≤ chebyshevLogRatio n := by
  norm_cast
  rw [psi_sub_eq_sum_Ioc (show 5 * n ≤ 30 * n by omega)]
  exact sum_le_chebyshevLogRatio (Ioc_subset_Ioc_left (Nat.zero_le _))
    fun _ hd => weight_eq_one_of_mem_top hd

open Chebyshev in
/-- At scale `210n`, both `(35n, 210n]` and `(21n, 30n]` contribute their full von Mangoldt
weight. On the second interval the integer quotient is `7`, `8`, or `9`. -/
theorem psi_sub_add_psi_sub_le_chebyshevLogRatio (n : ℕ) :
    ψ (210 * (n : ℝ)) - ψ (35 * (n : ℝ)) + (ψ (30 * (n : ℝ)) - ψ (21 * (n : ℝ))) ≤
      chebyshevLogRatio (7 * n) := by
  have hdis : Disjoint (Ioc (35 * n) (210 * n)) (Ioc (21 * n) (30 * n)) := by
    refine disjoint_left.mpr fun d hd₁ hd₂ => ?_
    obtain ⟨h₁, -⟩ := mem_Ioc.mp hd₁
    obtain ⟨-, h₂⟩ := mem_Ioc.mp hd₂
    omega
  norm_cast
  rw [psi_sub_eq_sum_Ioc (show 35 * n ≤ 210 * n by omega),
    psi_sub_eq_sum_Ioc (show 21 * n ≤ 30 * n by omega), ← sum_union hdis]
  apply sum_le_chebyshevLogRatio
  · intro d hd
    rcases mem_union.mp hd with h | h <;> obtain ⟨hl, hu⟩ := mem_Ioc.mp h <;>
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro d hd
    rcases mem_union.mp hd with h | h
    · apply weight_eq_one_of_mem_top
      simpa only [← Nat.mul_assoc] using h
    · obtain ⟨hl, hu⟩ := mem_Ioc.mp h
      have hdpos : 0 < d := by omega
      have h₇ : 7 ≤ 30 * (7 * n) / d := (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
      have h₁₀ : 30 * (7 * n) / d < 10 := (Nat.div_lt_iff_lt_mul hdpos).mpr (by omega)
      exact (show ∀ k : Fin 10, 7 ≤ k.val → weight k.val = 1 by decide) ⟨_, h₁₀⟩ h₇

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
