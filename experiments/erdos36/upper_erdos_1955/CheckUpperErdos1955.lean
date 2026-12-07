import ErdosSwarm

/-!
# Check: Erdős #36, Erdős's minimum overlap upper bound `limsup M(N)/N ≤ 1/2`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos36/upper_erdos_1955/CheckUpperErdos1955.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos36.minimum_overlap.variants.upper.erdos_1955 :=
  @ErdosSwarm.Results.erdos_36_upper_erdos_1955

-- The same statement, written out token for token as in FC 36.lean:324-325.
section Literal

open scoped Topology
open Filter
open Erdos36

example :
    atTop.limsup MinOverlapQuotient ≤ (1 : ℝ) / 2 :=
  ErdosSwarm.Results.erdos_36_upper_erdos_1955

end Literal

-- The finite bound `M(n) ≤ n - n/2`, and the quotient bound `M(n)/n ≤ 1/2 + 1/(2n)`.
example (n : ℕ) : Erdos36.M n ≤ n - n / 2 := ErdosSwarm.Erdos36.M_le_sub_half n

example (n : ℕ) : Erdos36.MinOverlapQuotient n ≤ 1 / 2 + (1 / 2 : ℝ) / n :=
  ErdosSwarm.Erdos36.minOverlapQuotient_le n

-- With the accepted lower bound `n ≤ 4 M(n)`: M(1) = 1, M(2) = 1, M(5) ≤ 3 (FC's value is 3),
-- and 250 ≤ M(1000) ≤ 500.
example : Erdos36.M 1 = 1 := by
  have h1 := ErdosSwarm.Erdos36.le_four_mul_M 1
  have h2 := ErdosSwarm.Erdos36.M_le_sub_half 1
  omega

example : Erdos36.M 2 = 1 := by
  have h1 := ErdosSwarm.Erdos36.le_four_mul_M 2
  have h2 := ErdosSwarm.Erdos36.M_le_sub_half 2
  omega

example : Erdos36.M 5 ≤ 3 := ErdosSwarm.Erdos36.M_le_sub_half 5

example : 250 ≤ Erdos36.M 1000 ∧ Erdos36.M 1000 ≤ 500 := by
  have h1 := ErdosSwarm.Erdos36.le_four_mul_M 1000
  have h2 := ErdosSwarm.Erdos36.M_le_sub_half 1000
  omega

-- Both bounds together: `M(N)/N` lies in `[1/4, 1/2 + 1/(2N)]` for `N ≥ 1`.
example (N : ℕ) (hN : 0 < N) :
    (1 : ℝ) / 4 ≤ Erdos36.MinOverlapQuotient N ∧
      Erdos36.MinOverlapQuotient N ≤ 1 / 2 + (1 / 2 : ℝ) / N :=
  ⟨ErdosSwarm.Erdos36.quarter_le_minOverlapQuotient hN, ErdosSwarm.Erdos36.minOverlapQuotient_le N⟩

-- The middle-block splitting of `{1, …, 2n}` used for the upper bound.
example :
    ErdosSwarm.Erdos36.middle 4 = {3, 4, 5, 6} ∧ ErdosSwarm.Erdos36.ends 4 = {1, 2, 7, 8} := by
  decide

example :
    ErdosSwarm.Erdos36.middle 5 = {3, 4, 5, 6, 7} ∧
      ErdosSwarm.Erdos36.ends 5 = {1, 2, 8, 9, 10} := by
  decide

#print axioms ErdosSwarm.Results.erdos_36_upper_erdos_1955
#print axioms ErdosSwarm.Erdos36.M_le_sub_half
