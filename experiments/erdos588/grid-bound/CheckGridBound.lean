import ErdosSwarm

/-!
# The grid lower bound for `f_k(n)` in Erdős problem 588

`Erdos588.numLinesWithPointsMax k n` is the Formal Conjectures function `f_k(n)`: the largest
number of lines containing exactly `k` points of an `n`-point planar configuration with no `k+1`
points collinear. These examples check `d * k^(d-1) ≤ f_k(k^d)` for all `k ≥ 2`, `d ≥ 1`, and
its values at side length `4` in dimensions `1`, `2` and `3`.
-/

example {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    d * k ^ (d - 1) ≤ _root_.Erdos588.numLinesWithPointsMax k (k ^ d) :=
  ErdosSwarm.Erdos588.mul_pow_le_numLinesWithPointsMax hk hd

/-- A segment of `4` collinear points: one line. -/
example : 1 ≤ _root_.Erdos588.numLinesWithPointsMax 4 4 := by
  simpa using ErdosSwarm.Erdos588.mul_pow_le_numLinesWithPointsMax
    (k := 4) (d := 1) (by norm_num) le_rfl

/-- The `4 × 4` grid: `8` rows and columns. -/
example : 8 ≤ _root_.Erdos588.numLinesWithPointsMax 4 16 := by
  simpa using ErdosSwarm.Erdos588.mul_pow_le_numLinesWithPointsMax
    (k := 4) (d := 2) (by norm_num) (by norm_num)

/-- The projected `4 × 4 × 4` grid: `48` coordinate lines. -/
example : 48 ≤ _root_.Erdos588.numLinesWithPointsMax 4 64 := by
  simpa using ErdosSwarm.Erdos588.mul_pow_le_numLinesWithPointsMax
    (k := 4) (d := 3) (by norm_num) (by norm_num)

#print axioms ErdosSwarm.Erdos588.mul_pow_le_numLinesWithPointsMax
