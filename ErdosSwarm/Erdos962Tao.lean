import Mathlib
import FormalConjectures.ErdosProblems.«962»

/-!
# Erdős #962: `k(n) ≤ √n` (Tao's upper bound, with `ε = 0`)

FC `Erdos962.erdos_962.variants.tao_upper_bound` states
`∃ ε → 0, ∀ᶠ n, k n ≤ (1 + ε n) √n`, where `k n` is the largest `k ≤ n` such that some `m ≤ n`
has each of `m + 1, …, m + k` divisible by a prime `> k` (`Erdos962Prop n k`).

**Argument.** Let `k ≥ 1` and let `m ≤ n` witness `Erdos962Prop n k`. The window
`m + 1, …, m + k` contains the multiple `m + i = k t` of `k`, where `i = k − m % k` and
`t = m / k + 1`. A prime `p > k` divides `k t` but not `k`, so `p ∣ t` and `t ≥ k + 1`. Hence
`k (k + 1) ≤ m + i ≤ n + k`, that is `k² ≤ n` (`sq_le_of_prop`). So `k n ^ 2 ≤ n` (`k_sq_le`),
and the FC statement holds with `ε = 0` (`tao_upper_bound`).
-/

namespace ErdosSwarm.Erdos962

open Filter Real _root_.Erdos962

/-- If some window `m + 1, …, m + k` with `m ≤ n` has a prime factor `> k` at every place,
then `k² ≤ n`. -/
theorem sq_le_of_prop {n k : ℕ} (h : Erdos962Prop n k) : k ^ 2 ≤ n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨m, hmn, hm⟩ := h
  have hmod : m % k < k := Nat.mod_lt _ hk
  have hdm := Nat.div_add_mod m k
  obtain ⟨p, hp, hkp, hpd⟩ := hm (k - m % k) ⟨by omega, by omega⟩
  have heq : m + (k - m % k) = k * (m / k + 1) := by
    rw [mul_add, mul_one]; omega
  rw [heq] at hpd
  have hpt : p ∣ m / k + 1 := by
    rcases (Nat.Prime.dvd_mul hp).1 hpd with hpk | hpt
    · exact absurd (Nat.le_of_dvd hk hpk) (by omega)
    · exact hpt
  have ht : k + 1 ≤ m / k + 1 := le_trans hkp (Nat.le_of_dvd (Nat.succ_pos _) hpt)
  have hle : k * (m / k + 1) ≤ n + k := by rw [← heq]; omega
  nlinarith [Nat.mul_le_mul_left k ht]

open scoped Classical in
/-- `k(n)² ≤ n` for every `n`. -/
theorem k_sq_le (n : ℕ) : k n ^ 2 ≤ n := by
  by_cases h0 : k n = 0
  · rw [h0]; simp
  · exact sq_le_of_prop (Nat.findGreatest_of_ne_zero rfl h0)

/-- `k(n) ≤ √n` for every `n`. -/
theorem k_le_sqrt (n : ℕ) : (k n : ℝ) ≤ √n := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast k_sq_le n

/-- FC `erdos_962.variants.tao_upper_bound`, with `ε = 0`. -/
theorem tao_upper_bound :
    ∃ ε : ℕ → ℝ,
      (∀ δ > 0, ∀ᶠ n in atTop, |ε n| < δ) ∧
      ∀ᶠ n : ℕ in atTop,
          (k n : ℝ) ≤ (1 + ε n) * sqrt n :=
  ⟨fun _ => 0, fun δ hδ => Eventually.of_forall fun _ => by simpa using hδ,
    Eventually.of_forall fun n => by simpa using k_le_sqrt n⟩

end ErdosSwarm.Erdos962
