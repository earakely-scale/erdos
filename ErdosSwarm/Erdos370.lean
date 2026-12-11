import Mathlib
import FormalConjectures.ErdosProblems.«370»
import ErdosSwarm.Erdos368Subpower

/-!
# Erdős #370: consecutive integers whose prime factors are below their square roots

There are infinitely many `n` with `P(n) < √n` and `P(n+1) < √(n+1)`, where `P` is the largest
prime factor (FC `erdos_370`).

This follows from the accepted Schinzel bound `ErdosSwarm.Erdos368Subpower.subpower` with
`δ = 1/4`: for infinitely many `n`, the largest prime factor `F(n)` of `n(n+1)` is at most
`n^{1/4}`. For `n ≥ 2` the largest prime factors of `n` and of `n + 1` divide `n(n+1)`, so both
are at most `F(n) ≤ n^{1/4} < n^{1/2} ≤ √(n+1)`.
-/

namespace ErdosSwarm.Erdos370

open Filter

/-- The largest prime factor of `n` or of `n + 1` is at most the largest prime factor
`Erdos368.F n` of `n(n+1)`. -/
theorem maxPrimeFac_le_F {n k : ℕ} (hk : k = n ∨ k = n + 1) (hk1 : 1 < k) :
    k.maxPrimeFac ≤ Erdos368.F n := by
  unfold Erdos368.F
  have hd : k ∣ n * (n + 1) := by
    rcases hk with h | h <;> rw [h]
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
  have hn : n ≠ 0 := by rcases hk with h | h <;> omega
  exact Nat.le_maxPrimeFac (Nat.mul_ne_zero hn (Nat.succ_ne_zero n))
    (Nat.prime_maxPrimeFac_of_one_lt _ hk1) (Nat.maxPrimeFac_dvd.trans hd)

/-- If `F(n) ≤ n^{1/4}` and `n ≥ 2`, then `P(n) < √n` and `P(n+1) < √(n+1)`. -/
theorem lt_sqrt_of_F_le {n : ℕ} (hn : 2 ≤ n) (hF : (Erdos368.F n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ)) :
    (n.maxPrimeFac : ℝ) < √(n : ℝ) ∧ ((n + 1).maxPrimeFac : ℝ) < √((n : ℝ) + 1) := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hq : (n : ℝ) ^ (1 / 4 : ℝ) < √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  have hs : √(n : ℝ) ≤ √((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hA : (n.maxPrimeFac : ℝ) ≤ Erdos368.F n := by
    exact_mod_cast maxPrimeFac_le_F (Or.inl rfl) (by omega)
  have hB : ((n + 1).maxPrimeFac : ℝ) ≤ Erdos368.F n := by
    exact_mod_cast maxPrimeFac_le_F (Or.inr rfl) (by omega)
  exact ⟨by linarith, by linarith⟩

/-- **Erdős #370.** Infinitely many `n` have `P(n) < √n` and `P(n+1) < √(n+1)`. -/
theorem erdos_370 : type_of% @_root_.Erdos370.erdos_370 := by
  apply Nat.frequently_atTop_iff_infinite.mp
  refine ((ErdosSwarm.Erdos368Subpower.subpower (1 / 4) (by norm_num)).and_eventually
    (eventually_ge_atTop 2)).mono fun n hn => ?_
  have := lt_sqrt_of_F_le hn.2 hn.1
  simpa using this

end ErdosSwarm.Erdos370
