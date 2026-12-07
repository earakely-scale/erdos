import ErdosSwarm

/-!
# Check: Erdős #1084, `Erdos1084.erdos_1084.variants.upper_d1` (`f₁(n) = n - 1`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1084/upper_d1/CheckUpperD1.lean`
-/

open scoped EuclideanGeometry

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1084.erdos_1084.variants.upper_d1 :=
  ErdosSwarm.Results.erdos_1084_variants_upper_d1

-- The same statement, written out token for token as in FC 1084.lean:54.
section Literal

open Finset Filter Metric Real Erdos1084

variable {n : ℕ}

example : f 1 n = n - 1 := ErdosSwarm.Results.erdos_1084_variants_upper_d1

end Literal

-- The definition unfolded: the supremum over `1`-separated `n`-sets of the line.
example (n : ℕ) : (⨆ (s : Finset (ℝ^1)) (_ : s.card = n)
    (_ : Metric.IsSeparated' 1 (s : Set (ℝ^1))), unitDistNum s) = n - 1 :=
  ErdosSwarm.Erdos1084.f_one n

-- Small values.
example : Erdos1084.f 1 0 = 0 := ErdosSwarm.Erdos1084.f_one 0
example : Erdos1084.f 1 1 = 0 := ErdosSwarm.Erdos1084.f_one 1
example : Erdos1084.f 1 10 = 9 := ErdosSwarm.Erdos1084.f_one 10

-- The upper bound holds for every finite set of the line, separated or not.
example (s : Finset (ℝ^1)) : unitDistNum s ≤ s.card - 1 := ErdosSwarm.Erdos1084.unitDistNum_le s

-- The extremal configuration `0, 1, …, n - 1`.
example (n : ℕ) : (ErdosSwarm.Erdos1084.line n).card = n := ErdosSwarm.Erdos1084.card_line n
example (n : ℕ) : Metric.IsSeparated' 1 (ErdosSwarm.Erdos1084.line n : Set (ℝ^1)) :=
  ErdosSwarm.Erdos1084.isSeparated_line n
example (n : ℕ) : n - 1 ≤ unitDistNum (ErdosSwarm.Erdos1084.line n) :=
  ErdosSwarm.Erdos1084.le_unitDistNum_line n
example (i j : ℕ) : dist (ErdosSwarm.Erdos1084.pt i) (ErdosSwarm.Erdos1084.pt j) = |(i : ℝ) - j| :=
  ErdosSwarm.Erdos1084.dist_pt i j

#print axioms ErdosSwarm.Results.erdos_1084_variants_upper_d1
#print axioms ErdosSwarm.Erdos1084.f_one
