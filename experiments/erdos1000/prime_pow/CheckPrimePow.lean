import ErdosSwarm

/-! The prime-power formula for Erdős #1000 gives six new fractions at denominator nine. -/

example {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Erdos1000.phiSeq (fun k => p ^ k) (k + 1) = (p - 1) * p ^ k :=
  ErdosSwarm.Erdos1000PrimePow.phiSeq_prime_pow hp k

example : Erdos1000.phiSeq (fun k => 3 ^ k) 2 = 6 := by
  simpa using ErdosSwarm.Erdos1000PrimePow.phiSeq_prime_pow Nat.prime_three 1
