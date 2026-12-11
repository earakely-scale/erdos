import ErdosSwarm

/-!
# Check: Erdős #368, `erdos_368.variants.subpower`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos368/subpower/CheckSubpower.lean`
-/

open Filter

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos368.erdos_368.variants.subpower :=
  ErdosSwarm.Results.erdos_368_variants_subpower

-- The same statement, written out as in FC 368.lean.
example : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (Erdos368.F n : ℝ) ≤ (n : ℝ) ^ δ :=
  ErdosSwarm.Erdos368Subpower.subpower

-- The two steps.
example {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (h : p ∣ 2 ^ M - 1) : p ≤ 3 ^ M.totient :=
  ErdosSwarm.Erdos368Subpower.prime_le_of_dvd_two_pow_sub_one hp hM h

example {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ k : ℕ, 1 ≤ k → (((m ^ k).totient : ℕ) : ℝ) ≤ ε * (m ^ k : ℕ) :=
  ErdosSwarm.Erdos368Subpower.exists_totient_pow_le hε

-- Instance: `2^6 - 1 = 63 = 7 · 9` and `3^φ(6) = 9`, so `7 ≤ 9`.
example : 7 ≤ 3 ^ (6 : ℕ).totient :=
  ErdosSwarm.Erdos368Subpower.prime_le_of_dvd_two_pow_sub_one (by norm_num) (by norm_num)
    (by norm_num)

example : (6 : ℕ).totient = 2 := by decide

-- Instance: `F 63 = P(63 · 64) = 7`.
example : Erdos368.F 63 = 7 := by decide +kernel

/-- info: 'ErdosSwarm.Erdos368Subpower.subpower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos368Subpower.subpower

/--
info: 'ErdosSwarm.Results.erdos_368_variants_subpower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_368_variants_subpower
