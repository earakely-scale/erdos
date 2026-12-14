import ErdosSwarm.Erdos375Small

/-!
# Fixture for `ErdosSwarm.Erdos375Small`

FC `ErdosProblems/375.lean`, lines 42–43 (`Erdos375Prop`, the statement of `erdos_375`),
restated token for token and checked against `type_of%` by `rfl`, then proved with
`n ≤ 100000 →` added after `n ≥ 1`; the axioms are pinned.
-/

namespace Erdos375

open ErdosSwarm.Erdos375Check ErdosSwarm.Erdos375Small

example : (type_of% Erdos375.erdos_375) = Erdos375Prop := rfl

example : Erdos375Prop = ∀ n ≥ 1, ∀ k, (∀ i < k, ¬ (n + i + 1).Prime) →
    ∃ p : Fin k → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n + i + 1 := rfl

example : ∀ n ≥ 1, n ≤ 100000 → ∀ k, (∀ i < k, ¬ (n + i + 1).Prime) →
    ∃ p : Fin k → ℕ, p.Injective ∧ ∀ i, (p i).Prime ∧ p i ∣ n + i + 1 := erdos_375_le_100000

-- The window `(23, 29)`: `24 = 2³·3` and `27 = 3³` are both 6-smooth and both have largest
-- prime `3`, so `24` is an exception and gets `2`; `25` gets `5`; `26` and `28` keep a
-- cofactor `13`, `7` that is `≥ 6`.
example : wit 24 6 = 2 ∧ wit 25 6 = 5 ∧ wit 27 6 = 3 ∧ smooth 6 24 = true ∧ smooth 6 26 = false ∧
    cof (fl 6) 28 = 7 ∧ wchk 23 6 = true := by
  decide +kernel

-- Without the exception the window fails: `dflt` gives `3` for both `24` and `27`.
example : dflt 24 (fl 6) = 3 ∧ dflt 27 (fl 6) = 3 := by decide +kernel

-- The largest gap below `10⁵`: `31397` and `31469` are prime, with 71 non-primes between.
example : isP 31397 = true ∧ isP 31469 = true ∧ np 31398 128 = 31469 ∧ wchk 31397 72 = true := by
  decide +kernel

/-- info: 'ErdosSwarm.Erdos375Small.erdos_375_le_100000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_375_le_100000

end Erdos375
