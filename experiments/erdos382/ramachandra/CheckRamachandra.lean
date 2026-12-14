import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos382Ramachandra`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos382/ramachandra/CheckRamachandra.lean`

FC `382.lean`, line 129 (`erdos_382.variants.ramachandra`), restated token for token and checked
against `type_of% Erdos382.erdos_382.variants.ramachandra` by `rfl`. Then the Results export, the
sharp bound `(v − u + 1)² ≤ v` and two instances, and axiom pins.
-/

namespace Erdos382

example : (type_of% Erdos382.erdos_382.variants.ramachandra) =
    ∀ ε > (0 : ℝ), ∀ᶠ v : ℕ in Filter.atTop, ∀ u : ℕ, LargestPrimeRepeated u v →
      ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ((1 : ℝ) / 2 + ε) := rfl

-- The FC statement, from the Results export.
example : ∀ ε > (0 : ℝ), ∀ᶠ v : ℕ in Filter.atTop, ∀ u : ℕ, LargestPrimeRepeated u v →
      ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  ErdosSwarm.Results.erdos_382_variants_ramachandra

-- The sharp form, for every pair (no "v large" needed).
example {u v : ℕ} (h : LargestPrimeRepeated u v) : (v - u + 1) ^ 2 ≤ v :=
  ErdosSwarm.Erdos382Ramachandra.sq_le h

example {u v : ℕ} (h : LargestPrimeRepeated u v) : ((v - u : ℕ) : ℝ) < Real.sqrt v :=
  ErdosSwarm.Erdos382Ramachandra.lt_sqrt h

-- FC's test pair (48, 50): the largest prime 7 satisfies 2 < 7 and 7² ≤ 50.
example : 50 - 48 < Nat.maxPrimeFac (∏ m ∈ Finset.Icc 48 50, m) ∧
    Nat.maxPrimeFac (∏ m ∈ Finset.Icc 48 50, m) ^ 2 ≤ 50 :=
  ErdosSwarm.Erdos382Ramachandra.lt_and_sq_le largestPrimeRepeated_48_50

-- The accepted k = 18 window (t-a2ed559806): 19² ≤ v.
example : (4347828757731537962 - 4347828757731537944 + 1) ^ 2 ≤ 4347828757731537962 :=
  ErdosSwarm.Erdos382Ramachandra.sq_le
    ErdosSwarm.Erdos382Eighteen.largestPrimeRepeated_4347828757731537944

-- Consequence for `parts.ii`: a window with `k ≤ v − u` needs `(k + 1)² ≤ v`.
example {k u v : ℕ} (h : LargestPrimeRepeated u v) (hk : k ≤ v - u) : (k + 1) ^ 2 ≤ v :=
  (Nat.pow_le_pow_left (by omega) 2).trans (ErdosSwarm.Erdos382Ramachandra.sq_le h)

/-- info: 'ErdosSwarm.Results.erdos_382_variants_ramachandra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_382_variants_ramachandra

/-- info: 'ErdosSwarm.Erdos382Ramachandra.sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Ramachandra.sq_le

/-- info: 'ErdosSwarm.Erdos382Ramachandra.lt_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos382Ramachandra.lt_sqrt

end Erdos382
