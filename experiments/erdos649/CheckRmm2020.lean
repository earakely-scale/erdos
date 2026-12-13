import ErdosSwarm

/-!
# Check: Erdős #649, `erdos_649.variants.rmm_2020` (RMM 2020, Problem 6)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos649/CheckRmm2020.lean`
-/

-- The FC statement, taken verbatim by `type_of%` (both name forms).
example : type_of% @_root_.Erdos649.erdos_649.variants.rmm_2020 :=
  ErdosSwarm.Results.erdos_649_variants_rmm_2020

example : type_of% @Erdos649.erdos_649.variants.rmm_2020 :=
  ErdosSwarm.Results.erdos_649_variants_rmm_2020

-- The same statement, written out as in FC 649.lean:159-161.
section Literal

namespace Erdos649

example :
    {p : ℕ | p.Prime ∧ Odd p ∧
      ∀ n : ℕ, n.maxPrimeFac * (n + 1).maxPrimeFac ≠ 2 * p}.Infinite :=
  ErdosSwarm.Results.erdos_649_variants_rmm_2020

end Erdos649

end Literal

namespace ErdosSwarm.Erdos649Rmm

-- Aurifeuille at `ℓ = 7` (`j = 3`): `4^7 + 1 = 16385 = 113 · 145`, and `145 = 5 · 29`.
example : (2 ^ 7 + 1 - 2 ^ 4) * (2 ^ 7 + 1 + 2 ^ 4) = 4 ^ 7 + 1 := aurifeuille 3
example : 4 ^ 7 + 1 = 5 * 29 * 113 := by norm_num

-- `25 ∤ 4^ℓ + 1` for primes `ℓ ≠ 5`, e.g. `ℓ = 7`; it fails at `ℓ = 5` (`4^5 + 1 = 25 · 41`).
example : ¬ 25 ∣ 4 ^ 7 + 1 := not_twentyfive_dvd (by norm_num) (by norm_num)
example : 25 ∣ 4 ^ 5 + 1 := by norm_num

-- Both `29` and `113` have order `28 = 4 · 7` of `2`.
instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 113) := ⟨by norm_num⟩

example : orderOf (2 : ZMod 29) = 4 * 7 := orderOf_two_eq (by norm_num) (by norm_num) (by norm_num)
example : orderOf (2 : ZMod 113) = 4 * 7 := orderOf_two_eq (by norm_num) (by norm_num) (by norm_num)

-- Hence `29` is one of the primes of the set: no `n` has `P(n) P(n + 1) = 58`.
example : ∀ n : ℕ, n.maxPrimeFac * (n + 1).maxPrimeFac ≠ 2 * 29 :=
  maxPrimeFac_mul_ne (q := 113) (by norm_num) (by norm_num) (by norm_num)
    ((orderOf_two_eq (ℓ := 7) (by norm_num) (by norm_num) (by norm_num)).trans
      (orderOf_two_eq (ℓ := 7) (r := 113) (by norm_num) (by norm_num) (by norm_num)).symm)

example : 29 ∈ {p : ℕ | p.Prime ∧ Odd p ∧
    ∀ n : ℕ, n.maxPrimeFac * (n + 1).maxPrimeFac ≠ 2 * p} :=
  ⟨by norm_num, by decide, maxPrimeFac_mul_ne (q := 113) (by norm_num) (by norm_num) (by norm_num)
    ((orderOf_two_eq (ℓ := 7) (by norm_num) (by norm_num) (by norm_num)).trans
      (orderOf_two_eq (ℓ := 7) (r := 113) (by norm_num) (by norm_num) (by norm_num)).symm)⟩

-- Not every odd prime is in the set: `P(512) P(513) = 2 · 19` (`513 = 3³ · 19`).
example : (512 : ℕ).maxPrimeFac * (512 + 1).maxPrimeFac = 2 * 19 := by
  rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.maxPrimeFac_pow (by norm_num),
    Nat.prime_two.maxPrimeFac_eq_self, show (2 ^ 9 + 1 : ℕ) = 3 ^ 3 * 19 by norm_num,
    Nat.maxPrimeFac_mul (by norm_num) (by norm_num), Nat.maxPrimeFac_pow (by norm_num),
    Nat.prime_three.maxPrimeFac_eq_self, (show Nat.Prime 19 by norm_num).maxPrimeFac_eq_self]
  rfl

end ErdosSwarm.Erdos649Rmm

/-- info: 'ErdosSwarm.Results.erdos_649_variants_rmm_2020' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_649_variants_rmm_2020

/-- info: 'ErdosSwarm.Erdos649Rmm.maxPrimeFac_mul_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos649Rmm.maxPrimeFac_mul_ne

/-- info: 'ErdosSwarm.Erdos649Rmm.orderOf_two_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos649Rmm.orderOf_two_eq
