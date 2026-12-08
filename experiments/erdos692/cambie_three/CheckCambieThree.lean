import ErdosSwarm

/-!
# Fixture: Erdős #692, Cambie's `δ₁(3, 7) < δ₁(3, 6)` and `δ₁(3, 7) < δ₁(3, 8)`

Checks through `import ErdosSwarm` that the Formal Conjectures statement
`Erdos692.erdos_692.variants.cambie_three`, restated token for token, follows from
`ErdosSwarm.Erdos692.cambie_three`. It also checks the three densities `7/20`, `1/3` and
`38/105`, and the residue counts behind them.
-/

namespace Erdos692

open Filter

/-- The FC statement `erdos_692.variants.cambie_three`, token for token. -/
example :
    ∀ δ : ℕ → ℕ → ℝ, (∀ a b, IsDelta₁ a b (δ a b)) →
      δ 3 7 < δ 3 6 ∧ δ 3 7 < δ 3 8 :=
  ErdosSwarm.Erdos692.cambie_three

example : type_of% @Erdos692.erdos_692.variants.cambie_three :=
  ErdosSwarm.Results.erdos_692_variants_cambie_three

/-- The three densities. -/
example {δ : ℝ} (h : IsDelta₁ 3 6 δ) : δ = 7 / 20 := ErdosSwarm.Erdos692.delta_three_six h
example {δ : ℝ} (h : IsDelta₁ 3 7 δ) : δ = 1 / 3 := ErdosSwarm.Erdos692.delta_three_seven h
example {δ : ℝ} (h : IsDelta₁ 3 8 δ) : δ = 38 / 105 := ErdosSwarm.Erdos692.delta_three_eight h

/-- The decidable predicate is membership in `exactlyOneDivisorIn`. -/
example : exactlyOneDivisorIn 3 7 = {x | ErdosSwarm.Erdos692.OneDivisorIn 3 7 x} :=
  ErdosSwarm.Erdos692.exactlyOneDivisorIn_eq 3 7

/-- Spot checks in `(3, 7)`: `12` has the two divisors `4, 6`, `20` has the two divisors `4, 5`,
and `8` has only `4`. -/
example : 12 ∉ exactlyOneDivisorIn 3 7 := by
  rw [ErdosSwarm.Erdos692.exactlyOneDivisorIn_eq]; decide
example : 20 ∉ exactlyOneDivisorIn 3 7 := by
  rw [ErdosSwarm.Erdos692.exactlyOneDivisorIn_eq]; decide
example : 8 ∈ exactlyOneDivisorIn 3 7 := by
  rw [ErdosSwarm.Erdos692.exactlyOneDivisorIn_eq]; decide

/-- The residue counts. -/
example : Nat.count (ErdosSwarm.Erdos692.OneDivisorIn 3 6) 20 = 7 := by decide
example : Nat.count (ErdosSwarm.Erdos692.OneDivisorIn 3 7) 60 = 20 := by decide
example : Nat.count (ErdosSwarm.Erdos692.OneDivisorIn 3 8) 420 = 152 := by decide +kernel

end Erdos692

#print axioms ErdosSwarm.Erdos692.cambie_three
#print axioms ErdosSwarm.Results.erdos_692_variants_cambie_three
