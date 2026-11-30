import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace ErdosSwarm.Erdos252

open scoped Nat

/-- A rational factorial series has integral scaled tails once the cutoff reaches its denominator. -/
theorem tail_isInt_of_eq_div (a : ℕ → ℕ)
    (ha : Summable fun n => (a n : ℝ) / (n ! : ℝ))
    (p : ℤ) (q : ℕ) (hq : 0 < q)
    (h : ∑' n, (a n : ℝ) / (n ! : ℝ) = p / q) :
    ∀ N ≥ q, ∃ z : ℤ,
      ∑' j, (a (N + 1 + j) : ℝ) * (N ! : ℝ) / ((N + 1 + j) ! : ℝ) = z := by
  intro N hN
  have hquot {m : ℕ} (hm : 0 < m) (hd : m ∣ N !) :
      (N ! : ℝ) = (N ! / m : ℕ) * (m : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  let b (n : ℕ) : ℝ := (a n : ℝ) * (N ! : ℝ) / (n ! : ℝ)
  have hb (n : ℕ) : b n = (N ! : ℝ) * ((a n : ℝ) / (n ! : ℝ)) := by
    dsimp [b]
    rw [mul_comm (a n : ℝ), mul_div_assoc]
  have hs : Summable b := by
    rw [funext hb]
    exact ha.mul_left (N ! : ℝ)
  have htotal : ∑' n, b n = ((p * (N ! / q : ℕ) : ℤ) : ℝ) := by
    rw [tsum_congr hb, tsum_mul_left, h, hquot hq (Nat.dvd_factorial hq hN)]
    simp only [Int.cast_mul, Int.cast_natCast]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  have hprefix : ∑ n ∈ Finset.range (N + 1), b n =
      ((∑ n ∈ Finset.range (N + 1), a n * (N ! / n !) : ℕ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
    dsimp [b]
    rw [hquot (Nat.factorial_pos n) (Nat.factorial_dvd_factorial hn')]
    field_simp
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  rw [htotal, hprefix] at hsplit
  refine ⟨p * (N ! / q : ℕ) - (∑ n ∈ Finset.range (N + 1), a n * (N ! / n !) : ℕ), ?_⟩
  rw [Int.cast_sub, Int.cast_natCast]
  rw [← eq_sub_iff_add_eq'] at hsplit
  simpa only [b, Nat.add_comm] using hsplit

end ErdosSwarm.Erdos252
