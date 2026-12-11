import ErdosSwarm

/-!
# Checks for Erdős #727, `variants.k_1`

The literal FC statement, the `Results` export, the two-prime construction at `r = 7`,
`q = 11` (`n = 76`), the smallest positive member `n = 5`, and the axiom lists.
-/

open ErdosSwarm.Erdos727
open scoped Nat

/-- The literal FC statement (with `k = 1` substituted). -/
example : Set.Infinite {n : ℕ | (n + 1)! ^ 2 ∣ (2 * n)!} :=
  ErdosSwarm.Results.erdos_727_variants_k_1

example : type_of% @_root_.Erdos727.erdos_727.variants.k_1 := ErdosSwarm.Erdos727.erdos_727_k_1

/-- The construction at `r = 7`, `q = 11`: `3·7 + 1 ≤ 2·11`, `11 < 14`, so `n = 76` works. -/
example : (76 + 1)! ^ 2 ∣ (2 * 76)! :=
  factorial_sq_dvd_of_primes (q := 11) (r := 7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- The same instance by direct computation, and `n = 5` (`6!² = 518400` divides `10!`). -/
example : (76 + 1)! ^ 2 ∣ (2 * 76)! ∧ (5 + 1)! ^ 2 ∣ (2 * 5)! := by decide +kernel

/-- `n = 5` is the smallest positive member. -/
example : ∀ n, 1 ≤ n → n < 5 → ¬ (n + 1)! ^ 2 ∣ (2 * n)! := by decide +kernel

/-- The Kummer step at `p = 7`, `n = 76`: `76 mod 7 = 6`, `76 mod 49 = 27`, both carry. -/
example : 7 ^ 2 ∣ (76 + 76).choose 76 :=
  sq_dvd_choose_of_carries (by norm_num) (by norm_num) (by norm_num)

/-- info: 'ErdosSwarm.Erdos727.erdos_727_k_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms erdos_727_k_1

/-- info: 'ErdosSwarm.Results.erdos_727_variants_k_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_727_variants_k_1

/-- info: 'ErdosSwarm.Erdos727.sq_dvd_choose_of_carries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sq_dvd_choose_of_carries

/-- info: 'ErdosSwarm.Erdos727.factorial_sq_dvd_of_sq_dvd_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factorial_sq_dvd_of_sq_dvd_choose

/-- info: 'ErdosSwarm.Erdos727.factorial_sq_dvd_of_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms factorial_sq_dvd_of_primes

/-- info: 'ErdosSwarm.Erdos727.eventually_exists_partner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eventually_exists_partner
