import ErdosSwarm

/-!
# Check: Erdős #494, Selfridge–Straus for `k = 4`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/k_eq_4/CheckKEqFour.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.k_eq_4_card_gt_12 :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_4_card_gt_12

-- The same statement, written out as in FC 494.lean.
example : ∀ card > 12, Erdos494.Erdos494Unique 4 card :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_4_card_gt_12

-- Specializations: `|A| = |B| = 16` and `|A| = |B| = 24`. No prime `p > 4` divides `16` or `24`,
-- so the accepted `card_divisible_by_prime_gt_k` does not apply here.
example (A B : Finset ℂ) (hA : A.card = 16) (hB : B.card = 16)
    (h : Erdos494.sumMultiset A 4 = Erdos494.sumMultiset B 4) : A = B :=
  ErdosSwarm.Erdos494.KEqFour.k_eq_4_card_gt_12 16 (by norm_num) A B hA hB h
example (A B : Finset ℂ) (hA : A.card = 24) (hB : B.card = 24)
    (h : Erdos494.sumMultiset A 4 = Erdos494.sumMultiset B 4) : A = B :=
  ErdosSwarm.Erdos494.KEqFour.k_eq_4_card_gt_12 24 (by norm_num) A B hA hB h

-- The closed form of the coefficient, checked against the recursive definition.
example (n t : ℕ) :
    ErdosSwarm.Erdos494.PrimeDivisor.coeffM n t 4 = 4 * (n : ℤ) ^ 3 - 6 * (n : ℤ) ^ 2 * (2 ^ t + 2) +
      6 * n * 2 ^ t + 8 * n * (3 ^ t + 1) - 6 * 4 ^ t :=
  ErdosSwarm.Erdos494.KEqFour.coeffM_four n t
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 16 4 4 = -768 := by decide +kernel
-- The zeros at the small sizes, e.g. `n = 12, t = 6` and `n = 8, t = 7`.
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 12 6 4 = 0 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 8 7 4 = 0 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 4 4 4 = 0 := by decide +kernel

-- Nonvanishing away from the zero set, including the small sizes `n = 0, 5, 6, 7, 9, 10, 11`.
example {n t : ℕ} (hn : n ∉ ({1, 2, 3, 4, 8, 12} : Finset ℕ)) (ht : 1 ≤ t) :
    ErdosSwarm.Erdos494.PrimeDivisor.coeffM n t 4 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqFour.coeffM_four_ne_zero hn ht
example {t : ℕ} (ht : 1 ≤ t) : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 0 t 4 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqFour.coeffM_four_ne_zero (by decide) ht
example {t : ℕ} (ht : 1 ≤ t) : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 11 t 4 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqFour.coeffM_four_ne_zero (by decide) ht
-- The zero set is exact: `solutions` concludes `n ∈ {1, 2, 3, 4, 8, 12}`.
example {n t : ℕ} (ht : 1 ≤ t)
    (h0 : ErdosSwarm.Erdos494.PrimeDivisor.coeffM n t 4 = 0) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 8 ∨ n = 12 :=
  ErdosSwarm.Erdos494.KEqFour.solutions ht h0
-- The two-adic step: `32 ∤ 3·2ᵗ + 4·3ᵗ + 4`.
example {t : ℕ} (ht : 1 ≤ t) : (3 * 2 ^ t + 4 * 3 ^ t + 4) % 32 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqFour.R_mod ht

/--
info: 'ErdosSwarm.Results.erdos_494_variants_k_eq_4_card_gt_12' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_494_variants_k_eq_4_card_gt_12

/--
info: 'ErdosSwarm.Erdos494.KEqFour.solutions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos494.KEqFour.solutions
