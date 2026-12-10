import ErdosSwarm

/-!
# Check: Erdős #649, `erdos_649` and `erdos_649.variants.tong`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos649/CheckTong.lean`
-/

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos649.erdos_649 := ErdosSwarm.Results.erdos_649

example : type_of% @_root_.Erdos649.erdos_649.variants.tong :=
  ErdosSwarm.Results.erdos_649_variants_tong

-- The same statements, written out token for token as in FC 649.lean.
section Literal

namespace Erdos649

example :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q :=
  ErdosSwarm.Results.erdos_649

example (p : ℕ) (hp : p.Prime) :
    {q : ℕ |
      q.Prime ∧ ¬ ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q}.Infinite :=
  ErdosSwarm.Results.erdos_649_variants_tong p hp

end Erdos649

end Literal

section Cases

open Nat

-- `p = 2`, `q = 31`: `16 ∣ 32`, so no `n = 2^k` has `31 ∣ n + 1` with `P(n + 1) = 31`.
example : ¬ ∃ n : ℕ, n.maxPrimeFac = 2 ∧ (n + 1).maxPrimeFac = 31 :=
  ErdosSwarm.Erdos649.not_exists_of_dvd Nat.prime_two (by norm_num) (by norm_num [Nat.factorial])

-- `p = 3`, `q = 47`: `8 · 3! = 48 ∣ 48`.
example : ¬ ∃ n : ℕ, n.maxPrimeFac = 3 ∧ (n + 1).maxPrimeFac = 47 :=
  ErdosSwarm.Erdos649.not_exists_of_dvd Nat.prime_three (by norm_num) (by norm_num [Nat.factorial])

-- `p = 5`, `q = 2879 = 3 · 960 - 1` (prime), where `8 · 5! = 960`.
example : ¬ ∃ n : ℕ, n.maxPrimeFac = 5 ∧ (n + 1).maxPrimeFac = 2879 :=
  ErdosSwarm.Erdos649.not_exists_of_dvd Nat.prime_five (by norm_num) (by norm_num [Nat.factorial])

-- Sanity: for `p = 2`, `q = 3` there is a solution (`n = 2`), and `8 · 2! = 16 ∤ 4`.
example : ∃ n : ℕ, n.maxPrimeFac = 2 ∧ (n + 1).maxPrimeFac = 3 :=
  ⟨2, by decide +kernel, by decide +kernel⟩

-- The key step: primes `r ≤ p` are squares modulo `q` when `8 · p! ∣ q + 1`.
example : IsSquare ((3 : ℕ) : ZMod 47) :=
  ErdosSwarm.Erdos649.isSquare_prime_of_le (p := 3) (by norm_num) (by norm_num [Nat.factorial])
    Nat.prime_three le_rfl

end Cases

/--
info: 'ErdosSwarm.Results.erdos_649' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_649

/--
info: 'ErdosSwarm.Results.erdos_649_variants_tong' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_649_variants_tong
