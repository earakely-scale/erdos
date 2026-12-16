import ErdosSwarm

/-! The powers-of-two formula for Erdős #1000 gives four new fractions at denominator eight. -/

example (k : ℕ) : Erdos1000.phiSeq (fun k => 2 ^ k) (k + 1) = 2 ^ k :=
  ErdosSwarm.Erdos1000PowTwo.phiSeq_two_pow k

example : Erdos1000.phiSeq (fun k => 2 ^ k) 3 = 4 := by
  simpa using ErdosSwarm.Erdos1000PowTwo.phiSeq_two_pow 2
