import ErdosSwarm.Erdos252
import Mathlib.NumberTheory.Real.Irrational

namespace ErdosSwarm.Erdos252

open scoped Nat

/-- Tail criterion: if, for infinitely many `p`, the scaled tail
`(p-1)! · ∑_{n ≥ p} a n / n!` lies strictly between two consecutive integers, then
`∑ a n / n!` is irrational. Built on `tail_isInt_of_eq_div`. -/
theorem irrational_of_tail_between (a : ℕ → ℕ)
    (hs : Summable fun n : ℕ => (a n : ℝ) / (n ! : ℝ))
    (H : ∀ N : ℕ, ∃ p ≥ N, ∃ m : ℤ,
      (m : ℝ) < ∑' j : ℕ, (a (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) ∧
      ∑' j : ℕ, (a (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) < m + 1) :
    Irrational (∑' n : ℕ, (a n : ℝ) / (n ! : ℝ)) := by
  rintro ⟨r, hr⟩
  have hq : ∑' n : ℕ, (a n : ℝ) / (n ! : ℝ) = (r.num : ℝ) / (r.den : ℕ) := by
    rw [← hr, Rat.cast_def]
  obtain ⟨p, hp, m, hlo, hhi⟩ := H (r.den + 1)
  obtain ⟨z, hz⟩ := tail_isInt_of_eq_div a hs r.num r.den r.den_pos hq (p - 1) (by omega)
  have hp1 : p - 1 + 1 = p := by omega
  have htail : ∑' j : ℕ, (a (p + j) : ℝ) * ((p - 1)! : ℝ) / ((p + j)! : ℝ) = z := by
    rw [← hz]
    refine tsum_congr fun j => ?_
    rw [hp1]
  rw [htail] at hlo hhi
  have h1 : m < z := by exact_mod_cast hlo
  have h2 : z < m + 1 := by exact_mod_cast hhi
  omega

end ErdosSwarm.Erdos252
