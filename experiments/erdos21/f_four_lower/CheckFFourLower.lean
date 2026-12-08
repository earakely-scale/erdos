import ErdosSwarm

/-! Check the nine-member lower bound and `f 4 = 9` for Erdős #21 through the root import. -/

example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 4 F) : 9 ≤ F.card :=
  ErdosSwarm.Erdos21.nine_le_card F hF

example : 9 ≤ Erdos21.f 4 := ErdosSwarm.Erdos21.nine_le_f_four

example : Erdos21.f 4 = 9 := ErdosSwarm.Erdos21.f_four

/-- No family of at most eight members is an Erdős–Lovász family of order four. -/
example (F : Finset (Finset ℕ)) (hcard : F.card ≤ 8) : ¬ Erdos21.IsErdosLovaszFamily 4 F :=
  fun hF => by have := ErdosSwarm.Erdos21.nine_le_card F hF; omega

#print axioms ErdosSwarm.Erdos21.nine_le_card
#print axioms ErdosSwarm.Erdos21.nine_le_f_four
#print axioms ErdosSwarm.Erdos21.f_four
