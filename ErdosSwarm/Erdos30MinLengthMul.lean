import ErdosSwarm.Erdos30MinLengthGaps
import ErdosSwarm.Erdos30NineMarks

/-!
# Repeated blocks in a shortest Golomb ruler

A ruler with `m * k + 1` marks has `m` consecutive blocks of `k` gaps. Each block spans at
least `minLength (k + 1) - 1` units. Iterating `minLength_add_le` gives the corresponding
lower bound on the whole span. For blocks of eight gaps the known minimum span is 44.
This finite estimate does not decide Erdős Problem 30.
-/

namespace ErdosSwarm.Erdos30

/-- The minimum span for `m * k` gaps is at least `m` times the minimum span for `k` gaps. -/
theorem mul_minLength_sub_one_lt (m k : ℕ) :
    m * (minLength (k + 1) - 1) < minLength (m * k + 1) := by
  induction m with
  | zero =>
    rw [zero_mul, zero_mul]
    exact (Nat.zero_le _).trans_lt (strictMono_minLength (Nat.zero_lt_succ 0))
  | succ m ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    have hk : 0 < minLength (k + 1) :=
      (Nat.zero_le _).trans_lt (strictMono_minLength k.lt_succ_self)
    have hadd := minLength_add_le (m * k) k
    omega

/-- The shortest interval containing a nine-element Sidon set has 45 integers. -/
theorem minLength_nine : minLength 9 = 45 :=
  (isLeast_le_h_table (9, 45) (by decide)).csInf_eq

/-- Each block of eight gaps contributes at least 44 units to the span. -/
theorem fortyFour_mul_lt_minLength (m : ℕ) : 44 * m < minLength (8 * m + 1) := by
  have h := mul_minLength_sub_one_lt m 8
  rw [show 8 + 1 = 9 by rfl, minLength_nine, Nat.mul_comm m, Nat.mul_comm m] at h
  exact h

end ErdosSwarm.Erdos30
