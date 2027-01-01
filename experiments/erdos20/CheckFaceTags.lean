import ErdosSwarm

/-! The seven-edge seed and the face construction, including rank-zero tails. -/

open ErdosSwarm.Erdos20

example : Pack 4 2 2 7 := Pack.seven

example {a c n : ℕ} (ha : Pack 4 2 (n+2) a) (hc : Pack 4 3 n c) :
    Pack 4 2 (n+3) (3*a+4*c) := Pack.faceTags ha hc

example : Pack 4 2 3 25 :=
  Pack.faceTags (n := 0) (c := 1) Pack.seven (Pack.empty (by decide) (by decide))

#print axioms ErdosSwarm.Erdos20.Pack.seven
#print axioms ErdosSwarm.Erdos20.Pack.faceTags
