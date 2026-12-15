import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #1, `erdos_1.variants.lb` (Erdős–Moser). Run from the repository root with
`lake env lean -DwarningAsError=true` on this file; the expected output is empty.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos1.erdos_1.variants.lb :=
  ErdosSwarm.Results.erdos_1_variants_lb

open Filter
open scoped Topology Real

namespace Erdos1

-- the FC statement, token for token (FC 1.lean, `theorem erdos_1.variants.lb`)
set_option linter.unusedVariables false in
example : ∃ (o : ℕ → ℝ) (_ : o =o[atTop] (1 : ℕ → ℝ)),
    ∀ (N : ℕ) (A : Finset ℕ) (h : IsSumDistinctSet A N),
    (1 / 4 - o A.card) * 2 ^ A.card / (A.card : ℝ).sqrt ≤ N :=
  ErdosSwarm.Results.erdos_1_variants_lb

end Erdos1

-- the exact second-moment bound, for nonempty sum-distinct `A ⊆ {1, …, N}`
example {N : ℕ} {A : Finset ℕ} (h : Erdos1.IsSumDistinctSet A N) (hA : A.Nonempty) :
    (4 : ℤ) ^ A.card ≤ 16 * A.card * (N : ℤ) ^ 2 :=
  ErdosSwarm.Erdos1Lb.four_pow_le h hA

-- the variance identity
example (A : Finset ℕ) :
    ∑ S ∈ A.powerset, (2 * ((S.sum id : ℕ) : ℤ) - ((A.sum id : ℕ) : ℤ)) ^ 2
      = 2 ^ A.card * ∑ a ∈ A, ((a : ℕ) : ℤ) ^ 2 :=
  ErdosSwarm.Erdos1Lb.sum_powerset_sq A

-- `m` distinct integers
example (X : Finset ℤ) :
    ∑ j ∈ Finset.range X.card, ((j : ℕ) : ℤ) ^ 2 ≤ 4 * ∑ x ∈ X, x ^ 2 :=
  ErdosSwarm.Erdos1Lb.sum_range_sq_le X

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_1_variants_lb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1_variants_lb
