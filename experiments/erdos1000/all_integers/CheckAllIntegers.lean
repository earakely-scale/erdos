import ErdosSwarm

/-! # Euler's totient along the sequence of positive integers in Erdős #1000 -/

open Erdos1000 ErdosSwarm.Erdos1000Limsup

example (k : ℕ) : phiSeq (fun k => k + 1) k = (k + 1).totient := phiSeq_succ k

example : phiSeq (fun k => k + 1) 5 = 2 := by decide
