import ErdosSwarm

/-!
# Fixture for Erdős #889 `v0_gt_1` (Erdős–Selfridge)

Root-only check (`import ErdosSwarm`): the exported theorem has exactly FC's type, the
literal FC statement follows, and the witnesses `k ∈ {0, 1, 2}` used by the proof are
evaluated on small cases.
-/

open ErdosSwarm.Erdos889

/-- The Results entry and the literal FC statement. -/
example : type_of% @_root_.Erdos889.erdos_889.variants.v0_gt_1 :=
  ErdosSwarm.Results.erdos_889_variants_v0_gt_1

open Erdos889 in
example :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n :=
  v0_gt_1

/-- The two exponential equations behind the case analysis. -/
example {m c : ℕ} (h : 2 ^ m + 1 = 3 ^ c) : m = 1 ∨ m = 3 := two_pow_add_one_eq_three_pow h
example {a b : ℕ} (h : 3 ^ b + 1 = 2 ^ a) : a ≤ 2 := le_two_of_three_pow_add_one_eq h

/-- Their solutions do occur: `2 + 1 = 3`, `8 + 1 = 9`, and `3 + 1 = 4`. -/
example : 2 ^ 1 + 1 = 3 ^ 1 ∧ 2 ^ 3 + 1 = 3 ^ 2 ∧ 3 ^ 1 + 1 = 2 ^ 2 := by norm_num

/-- Witnesses: `k = 0` for `n = 6 = 2·3`, `k = 1` for `n = 5` (`6 = 2·3`), `k = 2` for the
Mersenne prime `n = 31` (`33 = 3·11`) and the Fermat prime power `n = 256`
(`258 = 2·3·43`, so its odd primes `3, 43` are new). -/
example : Erdos889.v 6 0 = 2 := by decide +kernel
example : Erdos889.v 5 1 = 2 := by decide +kernel
example : Erdos889.v 31 2 = 2 := by decide +kernel
example : Erdos889.v 256 0 = 1 ∧ Erdos889.v 256 1 = 1 ∧ Erdos889.v 256 2 = 2 := by
  decide +kernel

/-- An exception: for `n = 8` no `k ≤ 12` gives two new primes (`8, 9, 10, 11` have at most
one prime factor above `k`, and `8 + k < (k + 1) ^ 2` afterwards). -/
example : ∀ k < 13, Erdos889.v 8 k ≤ 1 := by decide +kernel

#print axioms v0_gt_1
#print axioms ErdosSwarm.Results.erdos_889_variants_v0_gt_1
#print axioms two_pow_add_one_eq_three_pow
#print axioms le_two_of_three_pow_add_one_eq
