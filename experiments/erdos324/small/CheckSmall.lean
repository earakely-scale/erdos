import ErdosSwarm

/-!
# Fixture for `ErdosSwarm.Erdos324Small`

FC `324.lean`, `erdos_324.variants.quintic`, restated token for token and checked against its
`type_of%` by `rfl`. The bounded theorems are then applied, a few checker values are evaluated,
and the axioms are pinned.
-/

namespace Erdos324

open scoped Polynomial

example : (type_of% Erdos324.erdos_324.variants.quintic) =
    {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => a ^ 5 + b ^ 5 := rfl

example : ∀ a b c d : ℕ, a < b → c < d → b ≤ 200 → a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 →
    a = c ∧ b = d :=
  ErdosSwarm.Erdos324Small.quintic_le_200

example : {(a, b) : ℕ × ℕ | a < b ∧ b ≤ 200}.InjOn fun (a, b) => a ^ 5 + b ^ 5 :=
  ErdosSwarm.Erdos324Small.quintic_injOn_le_200

-- One collision with the other pair unbounded: `(199, 200)` against any `(c, d)`.
example (c d : ℕ) (hcd : c < d) (h : 199 ^ 5 + 200 ^ 5 = c ^ 5 + d ^ 5) : c = 199 ∧ d = 200 := by
  obtain ⟨h1, h2⟩ := ErdosSwarm.Erdos324Small.quintic_le_200 199 200 c d (by norm_num) hcd
    (by norm_num) h
  exact ⟨h1.symm, h2.symm⟩

-- `(199, 200)` needs `y = 201, …, 229`: `229 ^ 5 ≤ 199 ^ 5 + 200 ^ 5 < 230 ^ 5`.
example : 229 ^ 5 ≤ 199 ^ 5 + 200 ^ 5 ∧ 199 ^ 5 + 200 ^ 5 < 230 ^ 5 := by norm_num
example : ErdosSwarm.Erdos324Small.checkPair 199 200 = true := by decide +kernel

-- The root guess and the certificate for `t = 3 ^ 5 + 1 = 244`: `3 ^ 5 < 244 < 4 ^ 5`.
example : ErdosSwarm.Erdos324Small.root5Aux 244 64 0 10 = 3 := by decide
example : ErdosSwarm.Erdos324Small.notFifth 244 10 = true := by decide
-- A fifth power fails the certificate.
example : ErdosSwarm.Erdos324Small.notFifth 243 10 = false := by decide

/-- info: 'ErdosSwarm.Erdos324Small.quintic_le_200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos324Small.quintic_le_200

/-- info: 'ErdosSwarm.Erdos324Small.quintic_injOn_le_200' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos324Small.quintic_injOn_le_200

end Erdos324
