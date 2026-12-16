import ErdosSwarm

/-!
# The first term and the average bounds for Erdős #1000
-/

open Erdos1000 ErdosSwarm.Erdos1000Limsup

example (n : ℕ → ℕ) : phiSeq n 0 = n 0 := phiSeq_zero n

example (n : ℕ → ℕ) (N : ℕ) : 0 ≤ phiAvg n N := phiAvg_nonneg n N

example (n : ℕ → ℕ) (N : ℕ) : phiAvg n N ≤ 1 := phiAvg_le_one n N

example : phiSeq (fun k => k + 1) 0 = 1 := by decide
