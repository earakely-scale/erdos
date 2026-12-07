import ErdosSwarm

/-! Root-import checks for the transversal lower bound and the exact singleton threshold. -/

namespace CheckF

theorem pow_lt_f {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : k ^ n < _root_.Erdos20.f n (k + 1) :=
  ErdosSwarm.Erdos20.pow_lt_f hn hk

theorem f_one {k : ℕ} (hk : 2 ≤ k) : _root_.Erdos20.f 1 k = k :=
  ErdosSwarm.Erdos20.f_one hk

example : Erdos20.f 1 5 = 5 := ErdosSwarm.Erdos20.f_one (by decide)

example : 8 < Erdos20.f 3 3 :=
  ErdosSwarm.Erdos20.pow_lt_f (n := 3) (k := 2) (by decide) (by decide)

#print axioms ErdosSwarm.Erdos20.pow_lt_f
#print axioms ErdosSwarm.Erdos20.f_one

end CheckF
