import ErdosSwarm

/-! Check the logarithmic upper bound on the Formal Conjectures threshold. -/

open ErdosSwarm.Erdos20
open Erdos20 (f)

example {n k l : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hl : n < 2 ^ l) :
    f n k ≤ (32 * k * l) ^ n + 1 :=
  f_le_of_lt_two_pow hn hk hl

example {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    f n k ≤ (32 * k * (Nat.log 2 n + 1)) ^ n + 1 :=
  f_le_log hn hk

example {k : ℕ} (hk : 1 ≤ k) : f 1 k ≤ 32 * k + 1 := by
  simpa using f_le_log (n := 1) (by decide) hk

example : f 8 3 ≤ 384 ^ 8 + 1 :=
  f_le_of_lt_two_pow (l := 4) (by decide) (by decide) (by decide)

#print axioms ErdosSwarm.Erdos20.f_le_of_lt_two_pow
#print axioms ErdosSwarm.Erdos20.f_le_log
