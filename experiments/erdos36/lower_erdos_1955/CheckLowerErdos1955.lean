import ErdosSwarm

/-!
# Check: Erdős #36, Erdős's lower bound `1/4 ≤ liminf M(N)/N`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos36/lower_erdos_1955/CheckLowerErdos1955.lean`
-/

open Filter

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos36.minimum_overlap.variants.lower.erdos_1955 :=
  @ErdosSwarm.Results.erdos_36_lower_erdos_1955

-- The same statement, written out token for token as in FC 36.lean:269-270.
section Literal

open Erdos36

example : (1 : ℝ) / 4 ≤ atTop.liminf MinOverlapQuotient :=
  ErdosSwarm.Erdos36.erdos_1955

end Literal

-- The counting bound for one splitting: `{1, 4}`, `{2, 3}` of `{1, …, 4}` has `2 ≤ 4 · MaxOverlap`.
example : 2 ≤ 4 * Erdos36.MaxOverlap {1, 4} {2, 3} :=
  ErdosSwarm.Erdos36.le_four_mul_maxOverlap 2 {1, 4} {2, 3} (by decide) (by decide) rfl rfl

-- The two bounds on `M n` for every `n`, and at `n = 1000`: `250 ≤ M 1000 ≤ 1000`.
example (n : ℕ) : n ≤ 4 * Erdos36.M n ∧ Erdos36.M n ≤ n :=
  ⟨ErdosSwarm.Erdos36.le_four_mul_M n, ErdosSwarm.Erdos36.M_le n⟩
example : 250 ≤ Erdos36.M 1000 ∧ Erdos36.M 1000 ≤ 1000 :=
  ⟨by have := ErdosSwarm.Erdos36.le_four_mul_M 1000; omega, ErdosSwarm.Erdos36.M_le 1000⟩

-- Consistent with FC's computed values `M 1 = 1`, `M 5 = 3`: `1 ≤ 4 · 1` and `5 ≤ 4 · 3`.
example : 1 ≤ 4 * Erdos36.M 1 := ErdosSwarm.Erdos36.le_four_mul_M 1
example : 5 ≤ 4 * Erdos36.M 5 := ErdosSwarm.Erdos36.le_four_mul_M 5

-- The quotient lies in `[1/4, 1]` for every `N ≥ 1`.
example (N : ℕ) (hN : 0 < N) :
    (1 : ℝ) / 4 ≤ Erdos36.MinOverlapQuotient N ∧ Erdos36.MinOverlapQuotient N ≤ 1 :=
  ⟨ErdosSwarm.Erdos36.quarter_le_minOverlapQuotient hN,
    ErdosSwarm.Erdos36.minOverlapQuotient_le_one N⟩

#print axioms ErdosSwarm.Results.erdos_36_lower_erdos_1955
#print axioms ErdosSwarm.Erdos36.erdos_1955
#print axioms ErdosSwarm.Erdos36.le_four_mul_maxOverlap
#print axioms ErdosSwarm.Erdos36.le_four_mul_M
