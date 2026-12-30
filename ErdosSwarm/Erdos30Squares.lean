import ErdosSwarm.Erdos30

/-!
# Testing Erdős Problem 30 on perfect squares

Between consecutive squares, monotonicity bounds `h N` by its values at the
two endpoints, while `√N` changes by at most one. This gives equivalent
formulations of the conjecture and its bounded-error variant. It gives no
new bound for `h`.
-/

namespace ErdosSwarm.Erdos30

open Asymptotics Filter

local notation "h" => _root_.Erdos30.h

theorem isBigO_h_sub_sqrt_iff_squares {ε : ℝ} (hε : 0 ≤ ε) :
    ((fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      (fun m : ℕ => (h (m ^ 2) : ℝ) - m) =O[atTop] fun m : ℕ => (m : ℝ) ^ (2 * ε) := by
  constructor
  · intro hall
    have ht : Tendsto (fun m : ℕ => m ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    simpa only [Function.comp_def, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _),
      Real.rpow_mul (Nat.cast_nonneg _) 2 ε, Real.rpow_two] using hall.comp_tendsto ht
  · intro hsquares
    obtain ⟨C, hC, hc⟩ := hsquares.exists_nonneg
    obtain ⟨M, hM⟩ := eventually_atTop.mp hc.bound
    refine isBigO_iff.mpr ⟨C * 4 ^ ε + 1, ?_⟩
    filter_upwards [eventually_ge_atTop (M ^ 2), eventually_ge_atTop 1] with N hMN hN
    let m := Nat.sqrt N
    have hm : 1 ≤ m := Nat.le_sqrt'.mpr (by simpa using hN)
    have hleft : (h (m ^ 2) : ℝ) ≤ h N := Nat.cast_le.mpr (h_mono (Nat.sqrt_le' N))
    have hright : (h N : ℝ) ≤ h ((m + 1) ^ 2) :=
      Nat.cast_le.mpr (h_mono (Nat.lt_succ_sqrt' N).le)
    -- Both squares are at most 4N, so the same error estimate works at either end.
    have bound (k : ℕ) (hk : m ≤ k) (hk' : k ≤ m + 1) :
        |(h (k ^ 2) : ℝ) - k| ≤ C * 4 ^ ε * (N : ℝ) ^ ε := by
      have hkN : k ^ 2 ≤ 4 * N := calc
        k ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left (by omega) _
        _ = 4 * m ^ 2 := by ring
        _ ≤ 4 * N := Nat.mul_le_mul_left _ (Nat.sqrt_le' N)
      have he := hM k ((Nat.le_sqrt'.mpr hMN).trans hk)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
        Real.rpow_mul (Nat.cast_nonneg _) 2 ε, Real.rpow_two] at he
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
      exact he.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkN) hε) hC)
    have hlo := (abs_le.mp (bound m le_rfl (Nat.le_succ _))).1
    have hhi := (abs_le.mp (bound (m + 1) (Nat.le_succ _) le_rfl)).2
    rw [Nat.cast_add, Nat.cast_one] at hhi
    have hone := Real.one_le_rpow (show (1 : ℝ) ≤ N by exact_mod_cast hN) hε
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), add_mul, one_mul, abs_le]
    constructor
    · linarith only [hlo, hleft, hone, Real.real_sqrt_le_nat_sqrt_succ (a := N)]
    · linarith only [hhi, hright, hone, Real.nat_sqrt_le_real_sqrt (a := N)]

theorem forall_isBigO_h_sub_sqrt_iff_squares :
    (∀ ε > (0 : ℝ), (fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε) ↔
      ∀ ε > (0 : ℝ), (fun m : ℕ => (h (m ^ 2) : ℝ) - m) =O[atTop] fun m : ℕ => (m : ℝ) ^ ε := by
  constructor
  · intro hall ε hε
    have hhalf := half_pos hε
    simpa only [mul_div_cancel₀ ε (two_ne_zero' ℝ)] using
      (isBigO_h_sub_sqrt_iff_squares hhalf.le).mp (hall _ hhalf)
  · intro hsquares ε hε
    exact (isBigO_h_sub_sqrt_iff_squares hε.le).mpr (hsquares _ (by positivity))

theorem isBigO_one_h_sub_sqrt_iff_squares :
    ((fun N : ℕ => (h N : ℝ) - Real.sqrt N) =O[atTop] fun _ => (1 : ℝ)) ↔
      (fun m : ℕ => (h (m ^ 2) : ℝ) - m) =O[atTop] fun _ => (1 : ℝ) := by
  simpa using isBigO_h_sub_sqrt_iff_squares (le_refl (0 : ℝ))

end ErdosSwarm.Erdos30
