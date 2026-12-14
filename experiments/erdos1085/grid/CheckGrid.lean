import ErdosSwarm

/-!
# Check: Erdős #1085, the line `f₁(n) = n - 1` and the grid bound `2k(k - 1) ≤ f₂(k²)`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1085/grid/CheckGrid.lean`
-/

open Finset
open scoped EuclideanGeometry

-- The definition unfolded: the supremum over `n`-point sets of `ℝ^d`.
example : Erdos1085.f = fun d n => ⨆ (s : Finset (ℝ^d)) (_ : s.card = n), unitDistNum s := rfl

-- The grid, as defined in the task.
example (k : ℕ) : ErdosSwarm.Erdos1085.grid k =
    ((range k) ×ˢ (range k)).image fun ij => !₂[(ij.1 : ℝ), ij.2] := rfl

-- The four statements.
example (n : ℕ) : _root_.Erdos1085.f 1 n = n - 1 := ErdosSwarm.Erdos1085.f_line n
example (k : ℕ) : (ErdosSwarm.Erdos1085.grid k).card = k ^ 2 := ErdosSwarm.Erdos1085.card_grid k
example (k : ℕ) : 2 * k * (k - 1) ≤ unitDistNum (ErdosSwarm.Erdos1085.grid k) :=
  ErdosSwarm.Erdos1085.unitDistNum_grid k
example (k : ℕ) : 2 * k * (k - 1) ≤ _root_.Erdos1085.f 2 (k ^ 2) :=
  ErdosSwarm.Erdos1085.grid_le_f k

-- The 3 × 3 grid: nine points with at least 12 unit pairs.
example : 12 ≤ Erdos1085.f 2 9 := ErdosSwarm.Erdos1085.grid_le_f 3

-- Five points on a line: at most four unit pairs, and four are attained.
example : Erdos1085.f 1 5 = 4 := ErdosSwarm.Erdos1085.f_line 5

/-- info: 'ErdosSwarm.Erdos1085.f_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1085.f_line
/-- info: 'ErdosSwarm.Erdos1085.grid_le_f' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1085.grid_le_f
