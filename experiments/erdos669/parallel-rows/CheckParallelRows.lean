import ErdosSwarm

/-! The unrestricted line counts on parallel rows, including the grids of 60 and 12 points. -/

open ErdosSwarm.Erdos669

example {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (k - 1) * m ^ 2 ≤ _root_.Erdos669.maxLinesExactly k (k * (k - 1) * m) :=
  grid_le_maxLinesExactly hk m

example {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (k - 1) * m ^ 2 ≤ _root_.Erdos669.maxLinesAtLeast k (k * (k - 1) * m) :=
  grid_le_maxLinesAtLeast hk m

example : 75 ≤ _root_.Erdos669.maxLinesExactly 4 60 :=
  grid_le_maxLinesExactly (k := 4) (by decide) 5

example : 8 ≤ _root_.Erdos669.maxLinesExactly 3 12 :=
  grid_le_maxLinesExactly (k := 3) (by decide) 2

#print axioms ErdosSwarm.Erdos669.grid_le_ncard_linesWithPointsFor
#print axioms ErdosSwarm.Erdos669.grid_le_maxLinesExactly
#print axioms ErdosSwarm.Erdos669.grid_le_maxLinesAtLeast
