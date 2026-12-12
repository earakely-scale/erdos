import ErdosSwarm

/-!
# Check: Erdős #494, Selfridge–Straus for `k = 3`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/k_eq_3/CheckKEqThree.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.k_eq_3_card_gt_6 :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_3_card_gt_6

-- The same statement, written out as in FC 494.lean.
example : ∀ card > 6, card ≠ 27 → card ≠ 486 → Erdos494.Erdos494Unique 3 card :=
  ErdosSwarm.Results.erdos_494_variants_k_eq_3_card_gt_6

-- Specialization: `|A| = |B| = 8`. No prime `p > 3` divides `8`, so the accepted
-- `card_divisible_by_prime_gt_k` does not apply here.
example (A B : Finset ℂ) (hA : A.card = 8) (hB : B.card = 8)
    (h : Erdos494.sumMultiset A 3 = Erdos494.sumMultiset B 3) : A = B :=
  ErdosSwarm.Erdos494.KEqThree.k_eq_3_card_gt_6 8 (by norm_num) (by norm_num) (by norm_num)
    A B hA hB h

-- The closed form of the coefficient, and the exceptional zeros at `n = 27` and `n = 486`.
example (n t : ℕ) :
    ErdosSwarm.Erdos494.PrimeDivisor.coeffM n t 3 = 3 * (n : ℤ) ^ 2 - 3 * n * (2 ^ t + 1) + 2 * 3 ^ t :=
  ErdosSwarm.Erdos494.KEqThree.coeffM_three n t
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 27 5 3 = 0 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 486 9 3 = 0 := by decide +kernel
example : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 8 3 3 = 30 := by decide +kernel

-- Nonvanishing away from the exceptions, and the lifting-the-exponent step.
example {n t : ℕ} (hn : n ∉ ({1, 2, 3, 6, 27, 486} : Finset ℕ)) (ht : 1 ≤ t) :
    ErdosSwarm.Erdos494.PrimeDivisor.coeffM n t 3 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqThree.coeffM_three_ne_zero hn ht
-- The small non-exceptional sizes `n = 0, 4, 5` are covered too.
example {t : ℕ} (ht : 1 ≤ t) : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 0 t 3 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqThree.coeffM_three_ne_zero (by decide) ht
example {t : ℕ} (ht : 1 ≤ t) : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 4 t 3 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqThree.coeffM_three_ne_zero (by decide) ht
example {t : ℕ} (ht : 1 ≤ t) : ErdosSwarm.Erdos494.PrimeDivisor.coeffM 5 t 3 ≠ 0 :=
  ErdosSwarm.Erdos494.KEqThree.coeffM_three_ne_zero (by decide) ht
example {j t : ℕ} (ht : 1 ≤ t) (h : 3 ^ j ∣ 2 ^ t + 1) : 3 ^ j ≤ 3 * t :=
  ErdosSwarm.Erdos494.KEqThree.three_pow_le_of_dvd ht h

/--
info: 'ErdosSwarm.Results.erdos_494_variants_k_eq_3_card_gt_6' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_494_variants_k_eq_3_card_gt_6

/--
info: 'ErdosSwarm.Erdos494.KEqThree.coeffM_three_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos494.KEqThree.coeffM_three_ne_zero
