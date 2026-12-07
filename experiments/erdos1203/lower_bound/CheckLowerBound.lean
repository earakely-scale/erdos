import ErdosSwarm

/-! # Checking the lower bound `F(n) ≥ 1 - ε` for Erdős Problem 1203 -/

open Filter Real
open scoped ArithmeticFunction.omega

/-- The definition of `F` is the FC one. -/
example (n : ℕ) :
    _root_.Erdos1203.F n = ⨆ k : ℕ, (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ)) :=
  rfl

/-- The family defining `F n` is bounded above, so the supremum is a genuine one. -/
example (n : ℕ) :
    BddAbove (Set.range fun k : ℕ => (ω (n + k) : ℝ) * (log (log (k : ℝ)) / log (k : ℝ))) :=
  ErdosSwarm.Erdos1203.bddAbove_term n

/-- The bound holds for every `n`. -/
example {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 1 - ε ≤ _root_.Erdos1203.F n :=
  ErdosSwarm.Erdos1203.one_sub_le_F hε n

/-- The instance `ε = 1/2`: `F n ≥ 1/2` for all `n`. -/
example (n : ℕ) : (1 : ℝ) / 2 ≤ _root_.Erdos1203.F n := by
  have h := ErdosSwarm.Erdos1203.one_sub_le_F (ε := 1 / 2) (by norm_num) n
  linarith

/-- The exported theorem, by `type_of%`. -/
example : type_of% @_root_.Erdos1203.erdos_1203.variants.lower_bound :=
  ErdosSwarm.Results.erdos_1203_variants_lower_bound

/-- The same statement written out. -/
example : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, _root_.Erdos1203.F n ≥ 1 - ε :=
  ErdosSwarm.Erdos1203.lower_bound

#print axioms ErdosSwarm.Erdos1203.lower_bound
#print axioms ErdosSwarm.Erdos1203.one_sub_le_F
#print axioms ErdosSwarm.Erdos1203.bddAbove_term
#print axioms ErdosSwarm.Results.erdos_1203_variants_lower_bound
