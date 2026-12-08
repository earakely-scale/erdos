import ErdosSwarm

/-! Check the lower bound `n + 1 ≤ |F|` for Erdős–Lovász families through the root import. -/

open ErdosSwarm.Erdos21

/-- The general statement, restated. -/
example (n : ℕ) (hn : 2 ≤ n) (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily n F) :
    n + 1 ≤ F.card :=
  succ_le_card n hn F hF

example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 3 F) : 4 ≤ F.card :=
  ErdosSwarm.Erdos21.succ_le_card 3 (by norm_num) F hF

/-- For pairs the bound is attained: the triangle has `2 + 1 = 3` members (`f_two`). -/
example (F : Finset (Finset ℕ)) (hF : Erdos21.IsErdosLovaszFamily 2 F) : 3 ≤ F.card :=
  succ_le_card 2 le_rfl F hF

#print axioms succ_le_card
