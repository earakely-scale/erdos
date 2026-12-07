import ErdosSwarm

/-!
# Monotonicity checks for Erdős problem 669

Both bounds apply to lines through three points when the set grows from five to nine points.
-/

example (k : ℕ) : Monotone (_root_.Erdos669.maxLinesAtLeast k) :=
  ErdosSwarm.Erdos669.monotone_maxLinesAtLeast k

example (k : ℕ) : Monotone (_root_.Erdos669.maxLinesExactly k) :=
  ErdosSwarm.Erdos669.monotone_maxLinesExactly k

example : _root_.Erdos669.maxLinesAtLeast 3 5 ≤ _root_.Erdos669.maxLinesAtLeast 3 9 :=
  ErdosSwarm.Erdos669.monotone_maxLinesAtLeast 3 (by decide : 5 ≤ 9)

example : _root_.Erdos669.maxLinesExactly 3 5 ≤ _root_.Erdos669.maxLinesExactly 3 9 :=
  ErdosSwarm.Erdos669.monotone_maxLinesExactly 3 (by decide : 5 ≤ 9)

#print axioms ErdosSwarm.Erdos669.monotone_maxLinesAtLeast
#print axioms ErdosSwarm.Erdos669.monotone_maxLinesExactly
