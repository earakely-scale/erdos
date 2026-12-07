import ErdosSwarm

/-!
Fixture for Erdős #441, `erdos_441` (Erdős' construction does not always attain `g N`).
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos441.erdos_441 :=
  ErdosSwarm.Results.erdos_441

section Literal

open Erdos441

/-- The FC statement token for token (FC is inside `namespace Erdos441`). -/
example : ¬ ∀ N : ℕ, 1 ≤ N → g N = (erdosConstruction N).card :=
  ErdosSwarm.Results.erdos_441

end Literal

/-- The same statement with qualified names. -/
example : ¬ ∀ N : ℕ, 1 ≤ N → Erdos441.g N = (Erdos441.erdosConstruction N).card :=
  ErdosSwarm.Erdos441.erdos_441

/-- The divisor bound and the trivial upper bound, for every `N`. -/
example (N : ℕ) : N.divisors.card ≤ Erdos441.g N ∧ Erdos441.g N ≤ N :=
  ⟨ErdosSwarm.Erdos441.card_divisors_le_g N, ErdosSwarm.Erdos441.g_le N⟩

/-- The witness: at `N = 12` the construction is `{1, 2, 4}` while `g 12 ≥ 6`. -/
example : (Erdos441.erdosConstruction 12).card = 3 ∧ 6 ≤ Erdos441.g 12 :=
  ⟨by rw [ErdosSwarm.Erdos441.erdosConstruction_twelve]; rfl,
    ErdosSwarm.Erdos441.six_le_g_twelve⟩

/-- A second instance of the divisor bound: `g 60 ≥ 12` (the search finds `g 60 = 12`). -/
example : 12 ≤ Erdos441.g 60 :=
  (show (60 : ℕ).divisors.card = 12 by decide) ▸ ErdosSwarm.Erdos441.card_divisors_le_g 60

/-- `N = 1` is a degenerate counterexample too: the construction is empty but `g 1 = 1`. -/
example : Erdos441.erdosConstruction 1 = ∅ ∧ Erdos441.g 1 = 1 :=
  ⟨by decide, le_antisymm (ErdosSwarm.Erdos441.g_le 1)
    ((show (1 : ℕ).divisors.card = 1 by decide) ▸ ErdosSwarm.Erdos441.card_divisors_le_g 1)⟩

#print axioms ErdosSwarm.Results.erdos_441
#print axioms ErdosSwarm.Erdos441.card_divisors_le_g
#print axioms ErdosSwarm.Erdos441.g_le
