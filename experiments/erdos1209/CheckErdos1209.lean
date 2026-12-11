import ErdosSwarm

/-!
# Fixture for Erdős #1209 `parts.iii.a`

This file imports only the root (`import ErdosSwarm`). It checks that the Results entry has
exactly FC's type and that the literal FC statement follows from both exports. It also checks the
small cases behind the proof: `n = 0` fails at `k = 1`, and `n = 1` gives the Fermat numbers
`F_0, …, F_4 = 3, 5, 17, 257, 65537`, which are all prime, before `F_5 = 641 · 6700417`. The
mechanism of the `n ≥ 2` case shows up for `n = 3`: `p = 3 + 2 ^ (2 ^ 1) = 7` is prime,
`p - 1 = 2 · 3` with odd part `m = 3` and `φ(3) = 2`, and `7 ∣ 3 + 2 ^ (2 ^ (1 + 2)) = 259 = 7 · 37`.
-/

/-- The Results entry. -/
example : type_of% @_root_.Erdos1209.erdos_1209.parts.iii.a :=
  ErdosSwarm.Results.erdos_1209_parts_iii_a

-- The literal FC statement (FC 1209.lean:197-198, `namespace Erdos1209`).

namespace Erdos1209

example :
    ¬ ∃ n : ℕ, ∀ k : ℕ, (n + 2 ^ (2 ^ k)).Prime :=
  ErdosSwarm.Erdos1209.parts_iii_a

example :
    ¬ ∃ n : ℕ, ∀ k : ℕ, (n + 2 ^ (2 ^ k)).Prime :=
  ErdosSwarm.Results.erdos_1209_parts_iii_a

end Erdos1209

/-- `n = 0` fails at `k = 1`: `0 + 2 ^ (2 ^ 1) = 4`. -/
example : ¬ (0 + 2 ^ (2 ^ 1) : ℕ).Prime := by norm_num

/-- `n = 1`: the Fermat numbers `F_0, …, F_4` are prime, so `n = 1` survives `k ≤ 4`. -/
example : ∀ k < 5, (1 + 2 ^ (2 ^ k) : ℕ).Prime := by
  intro k hk
  interval_cases k <;> norm_num

/-- `n = 1` fails at `k = 5`: `F_5 = 4294967297 = 641 · 6700417` (Euler). -/
example : (1 + 2 ^ (2 ^ 5) : ℕ) = 641 * 6700417 ∧ ¬ (1 + 2 ^ (2 ^ 5) : ℕ).Prime := by
  norm_num

/-- The mechanism for `n = 3` with the prime `p = 3 + 2 ^ (2 ^ 1) = 7`: `p - 1 = 2 ^ 1 · 3`,
`φ(3) = 2`, and `p` divides the larger term `3 + 2 ^ (2 ^ (1 + 2)) = 259 = 7 · 37`. -/
example : (3 + 2 ^ (2 ^ 1) : ℕ) = 7 ∧ (7 : ℕ).Prime ∧ 7 - 1 = 2 ^ 1 * 3 ∧ Nat.totient 3 = 2 ∧
    (3 + 2 ^ (2 ^ (1 + 2)) : ℕ) = 7 * 37 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  rw [Nat.totient_prime Nat.prime_three]

/-- info: 'ErdosSwarm.Erdos1209.false_of_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1209.false_of_two_le

/-- info: 'ErdosSwarm.Erdos1209.parts_iii_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Erdos1209.parts_iii_a

/-- info: 'ErdosSwarm.Results.erdos_1209_parts_iii_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ErdosSwarm.Results.erdos_1209_parts_iii_a
