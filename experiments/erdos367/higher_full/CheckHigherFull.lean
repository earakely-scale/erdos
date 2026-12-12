import ErdosSwarm

/-!
# Check: Erdős #367, `erdos_367.variants.higher_full_parts`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos367/higher_full/CheckHigherFull.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos367.erdos_367.variants.higher_full_parts :=
  ErdosSwarm.Results.erdos_367_variants_higher_full_parts

-- The same statement, written out token for token as in FC 367.lean:106-109.
section Literal

open Asymptotics Filter Erdos367

example : ∀ r k : ℕ, 3 ≤ r → 2 ≤ k → ∃ ε : ℝ, 0 < ε ∧
      atTop.limsup (fun n ↦
        ((∏ m ∈ .Ico n (n + k), B r m : ℕ) / (n : ℝ) ^ (1 + ε) |>.toEReal)) = ⊤ :=
  ErdosSwarm.Results.erdos_367_variants_higher_full_parts

end Literal

-- The smallest witness: `r = 3`, `j = 3`, so `x = 9` and `n = 9³ − 1 = 728 = 2³ · 7 · 13`.
-- `B₃(728) = 2³` and `B₃(729) = 3⁶ = 9³`, so the product over `[728, 730)` is `8 · 729 = 5832`.
example : (2 ^ 3 + 1) ^ 3 - 1 = 728 := by norm_num
example : Erdos367.B 3 728 = 8 ∧ Erdos367.B 3 729 = 729 := by decide +kernel
example : ∏ m ∈ Finset.Ico 728 730, Erdos367.B 3 m = 5832 := by decide +kernel

-- The general product bound at this instance is attained: `2³ · 9³ = 5832`.
example : 2 ^ 3 * (2 ^ 3 + 1) ^ 3 ≤
    ∏ m ∈ Finset.Ico ((2 ^ 3 + 1) ^ 3 - 1) ((2 ^ 3 + 1) ^ 3 - 1 + 2), Erdos367.B 3 m :=
  ErdosSwarm.Erdos367.witness_prod (by norm_num) (by norm_num) (by norm_num)
example : 2 ^ 3 * (2 ^ 3 + 1) ^ 3 = 5832 := by norm_num

-- The ratio bound: `y = 2` has `2 · 2² ≤ 2³`, so `2 ≤ 5832 / 728^(1 + 1/6)` (`k = 2`).
example : (2 : ℝ) ≤
    ((∏ m ∈ Finset.Ico ((2 ^ 3 + 1) ^ 3 - 1) ((2 ^ 3 + 1) ^ 3 - 1 + 2), Erdos367.B 3 m : ℕ) : ℝ) /
      (((2 ^ 3 + 1) ^ 3 - 1 : ℕ) : ℝ) ^ (1 + 1 / (2 * ((3 : ℕ) : ℝ))) :=
  ErdosSwarm.Erdos367.witness_ratio (by norm_num) (by norm_num) (le_refl 2) (by norm_num)

-- `r`-full divisors: `2⁴ ∣ 4912 = 17³ − 1` and `17³` itself bound `B₃` from below.
example : 2 ^ 4 ≤ Erdos367.B 3 4912 :=
  ErdosSwarm.Erdos367.le_Br_of_dvd (by norm_num) (by norm_num)
    (ErdosSwarm.Erdos367.two_pow_full (by norm_num))
example : 17 ^ 3 ≤ Erdos367.B 3 (17 ^ 3) :=
  ErdosSwarm.Erdos367.le_Br_of_dvd (by norm_num) dvd_rfl
    (ErdosSwarm.Erdos367.pow_full (by norm_num))

/-- info: 'ErdosSwarm.Results.erdos_367_variants_higher_full_parts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_367_variants_higher_full_parts

/-- info: 'ErdosSwarm.Erdos367.witness_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos367.witness_ratio
